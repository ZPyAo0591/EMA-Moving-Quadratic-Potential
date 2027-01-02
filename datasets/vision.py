import os
import sys
import threading
from contextlib import contextmanager
from importlib import import_module
from pathlib import Path
from functools import partial

import torch
from torch.utils.data import DataLoader, Dataset
from torchvision import datasets, transforms

from .augmentation import AUGMENTATIONS, augmentation_policy, build_transform, center_crop_arr


IMAGE_DATASETS = {
    "mnist": (datasets.MNIST, 1, 28, 10, (0.1307,), (0.3081,)),
    "cifar10": (datasets.CIFAR10, 3, 32, 10, (0.4914, 0.4822, 0.4465), (0.2470, 0.2435, 0.2616)),
    "cifar100": (datasets.CIFAR100, 3, 32, 100, (0.5071, 0.4867, 0.4408), (0.2675, 0.2565, 0.2761)),
    "imagenet": (datasets.ImageFolder, 3, 224, 1000, (0.485, 0.456, 0.406), (0.229, 0.224, 0.225)),
}
LATENT_DATASETS = {"imagenet_latent": 1000}


def input_size(args, native_size):
    size = getattr(args, "input_size", None)
    if size is None:
        size = getattr(args, "image_size", None)
    size = native_size if size is None else size
    if not isinstance(size, int) or size < 1:
        raise ValueError("image_size must be a positive integer")
    return size


_HF_IMPORT_LOCK = threading.RLock()
_HF_MODULES_CACHE = {}
_LOCAL_DATASETS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _LOCAL_DATASETS_DIR.parent


def _is_local_datasets_module(module):
    mod_file = getattr(module, "__file__", None)
    if mod_file is not None:
        try:
            Path(mod_file).resolve().relative_to(_LOCAL_DATASETS_DIR)
            return True
        except ValueError:
            pass
    for path in getattr(module, "__path__", ()):
        try:
            if Path(path).resolve() == _LOCAL_DATASETS_DIR:
                return True
        except OSError:
            pass
    return False


@contextmanager
def _hf_datasets_context():
    """Import and access Hugging Face `datasets` without shadowing the local package."""
    with _HF_IMPORT_LOCK:
        current = sys.modules.get("datasets")
        if current is not None and not _is_local_datasets_module(current) and hasattr(current, "load_from_disk"):
            yield current
            return

        saved_path = list(sys.path)
        local_mods = {
            name: mod for name, mod in list(sys.modules.items())
            if name == "datasets" or name.startswith("datasets.")
        }
        for name in local_mods:
            sys.modules.pop(name, None)
        sys.path = [
            entry for entry in saved_path
            if Path(entry or ".").resolve() != _REPO_ROOT
        ]
        if _HF_MODULES_CACHE:
            sys.modules.update(_HF_MODULES_CACHE)
        try:
            hf_datasets = import_module("datasets")
            if _is_local_datasets_module(hf_datasets) or not hasattr(hf_datasets, "load_from_disk"):
                raise ImportError(
                    "Could not import Hugging Face 'datasets' package; install it with `pip install datasets`."
                )
            yield hf_datasets
        finally:
            current_hf = {
                name: mod for name, mod in list(sys.modules.items())
                if name == "datasets" or name.startswith("datasets.")
            }
            if current_hf:
                _HF_MODULES_CACHE.clear()
                _HF_MODULES_CACHE.update(current_hf)
            for name in current_hf:
                sys.modules.pop(name, None)
            sys.modules.update(local_mods)
            sys.path = saved_path


def _is_hf_arrow_split(path):
    return (path / "dataset_info.json").is_file()


def _detect_hf_imagenet(data_dir):
    root = Path(data_dir)
    for base in (root, root / "imagenet"):
        if (base / "dataset_dict.json").is_file():
            return "arrow_dict", base
        if any(_is_hf_arrow_split(base / name) for name in ("train", "validation", "val")):
            return "arrow_split", base
    for base in (root, root / "data", root / "imagenet", root / "imagenet" / "data"):
        if not base.is_dir():
            continue
        train_files = sorted(base.glob("train-*.parquet"))
        val_files = sorted(base.glob("validation-*.parquet"))
        fallback_val_files = sorted(base.glob("val-*.parquet"))
        files = {}
        if train_files:
            files["train"] = train_files
        if val_files:
            files["validation"] = val_files
        elif fallback_val_files:
            files["val"] = fallback_val_files
        if files:
            return "parquet", files
    return None


def _hf_split_name(split, available):
    if split == "train":
        if "train" in available:
            return "train"
    else:
        for candidate in ("validation", "val"):
            if candidate in available:
                return candidate
    raise FileNotFoundError(
        f"Requested ImageNet split {split!r} not found in available splits {sorted(available)}"
    )


class HFImageNet(Dataset):
    """ImageNet-1K loader for Hugging Face Arrow (save_to_disk) and Parquet layouts."""

    def __init__(self, data_dir, split, transform=None, *, source=None):
        if split not in ("train", "val", "test"):
            raise ValueError(f"Unsupported image split: {split!r}")
        if source is None:
            source = _detect_hf_imagenet(data_dir)
        if source is None:
            raise FileNotFoundError(
                f"Expected Hugging Face Arrow or Parquet ImageNet layout under {Path(data_dir)}"
            )
        self.data_dir = str(data_dir)
        self.split = split
        self.source = source
        self.transform = transform
        self.dataset = None
        self._pid = None
        ds = self._ensure_loaded()
        self._length = len(ds)
        with _hf_datasets_context() as hf_datasets:
            features = getattr(ds, "features", None)
            label_feature = features.get("label") if features is not None else None
            if isinstance(label_feature, hf_datasets.ClassLabel) and label_feature.names:
                self.class_to_idx = {name: idx for idx, name in enumerate(label_feature.names)}
            else:
                self.class_to_idx = {str(idx): idx for idx in range(1000)}

    def _ensure_loaded(self):
        pid = os.getpid()
        if self.dataset is not None and self._pid == pid:
            return self.dataset
        kind, target = self.source
        with _hf_datasets_context() as hf_datasets:
            if kind == "arrow_dict":
                ds_dict = hf_datasets.load_from_disk(str(target))
                hf_split = _hf_split_name(self.split, ds_dict.keys())
                ds = ds_dict[hf_split]
            elif kind == "arrow_split":
                available = [
                    name for name in ("train", "validation", "val")
                    if _is_hf_arrow_split(target / name)
                ]
                hf_split = _hf_split_name(self.split, available)
                ds = hf_datasets.load_from_disk(str(target / hf_split))
            elif kind == "parquet":
                hf_split = _hf_split_name(self.split, target.keys())
                data_files = {hf_split: [str(path) for path in target[hf_split]]}
                ds = hf_datasets.load_dataset("parquet", data_files=data_files, split=hf_split)
            else:
                raise ValueError(f"Unsupported Hugging Face ImageNet source kind: {kind!r}")
        self.dataset = ds
        self._pid = pid
        return ds

    def __len__(self):
        return self._length

    def __getitem__(self, index):
        ds = self._ensure_loaded()
        with _hf_datasets_context():
            row = ds[index]
            image = row["image"].convert("RGB")
        if self.transform is not None:
            image = self.transform(image)
        return image, int(row["label"])

    def __getstate__(self):
        state = self.__dict__.copy()
        state["dataset"] = None
        state["_pid"] = None
        return state


def imagenet_root(data_dir):
    root = Path(data_dir)
    for base in (root, root / "imagenet"):
        if (base / "train").is_dir() and not _is_hf_arrow_split(base / "train"):
            return base
    raise FileNotFoundError(
        f"Expected ImageNet train/ and val/ folders (or Hugging Face Arrow/Parquet) "
        f"under {root} or {root / 'imagenet'}"
    )


def open_imagenet_split(data_dir, split, transform):
    if split not in ("train", "val", "test"):
        raise ValueError(f"Unsupported image split: {split!r}")
    hf_source = _detect_hf_imagenet(data_dir)
    if hf_source is not None:
        return HFImageNet(data_dir, split, transform=transform, source=hf_source)
    directory = imagenet_root(data_dir) / ("train" if split == "train" else "val")
    return datasets.ImageFolder(str(directory), transform=transform)


def open_image_split(args, split, transform, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    dataset_class = IMAGE_DATASETS[dataset_name][0]
    if dataset_name == "imagenet":
        return open_imagenet_split(args.data_dir, split, transform)
    if split not in ("train", "test"):
        raise ValueError(f"{dataset_name} only has train and test splits")
    return dataset_class(args.data_dir, train=split == "train", transform=transform,
                         download=getattr(args, "download", True))


def image_loader(args, dataset, device, generator, shuffle=False):
    return DataLoader(
        dataset, batch_size=args.batch_size, shuffle=shuffle, num_workers=args.num_workers,
        pin_memory=device.type == "cuda", generator=generator,
    )


class Latent(Dataset):
    """Precomputed VAE mean and std, with one lazy H5 handle per worker."""

    def __init__(self, h5_file, dataset_type="train", *, num_classes=1000):
        import h5py

        self.h5_file = str(Path(h5_file).resolve())
        self.dataset_type = dataset_type
        self.latent_key = f"{dataset_type}_latents"
        self.label_key = f"{dataset_type}_labels"
        self.num_classes = num_classes
        self._file = None
        self._pid = None
        with h5py.File(self.h5_file, "r") as f:
            if self.latent_key not in f or self.label_key not in f:
                raise KeyError(f"Missing {self.latent_key} or {self.label_key} in {self.h5_file}")
            latents, labels = f[self.latent_key], f[self.label_key]
            if (latents.ndim != 4 or min(latents.shape[1:]) < 1
                    or latents.shape[1] % 2 or latents.shape[2] != latents.shape[3]
                    or latents.dtype.kind != "f"):
                raise ValueError("Expected VAE mean and std of shape [N, 2*C, H, H]")
            if len(latents) == 0 or labels.shape not in ((len(latents),), (len(latents), 1)) or labels.dtype.kind not in "iu":
                raise ValueError("Expected one integer class label per latent")
            self.num_samples = len(latents)
            self.stored_channels, self.image_size, _ = latents.shape[1:]
            self.channels = self.stored_channels // 2

    def __len__(self):
        return self.num_samples

    def _handle(self):
        import h5py

        pid = os.getpid()
        if self._file is None or self._pid != pid:
            self.close()
            self._file = h5py.File(self.h5_file, "r")
            self._pid = pid
        return self._file

    def __getitem__(self, index):
        f = self._handle()
        latent = torch.as_tensor(f[self.latent_key][index], dtype=torch.float32)
        label = torch.as_tensor(f[self.label_key][index], dtype=torch.long).reshape(())
        if not 0 <= label.item() < self.num_classes:
            raise ValueError(f"Class label out of range at index {index}")
        return latent, label

    def close(self):
        if getattr(self, "_file", None) is not None:
            self._file.close()
            self._file = None
        self._pid = None

    def __getstate__(self):
        state = self.__dict__.copy()
        state["_file"] = state["_pid"] = None
        return state

    def __del__(self):
        self.close()


class VisionData:
    """Image datasets, preprocessing and loaders for a single configuration."""

    def __init__(self, args, *, dataset_name=None):
        self.args = args
        self.name = args.dataset if dataset_name is None else dataset_name
        self.is_latent = self.name in LATENT_DATASETS

        if self.is_latent:
            self._latents = self._load_latents()
            train = self._latents["train"]
            self.channels = train.channels
            self.image_size = train.image_size
            self.num_classes = train.num_classes
            self.splits = tuple(self._latents)
        elif self.name in IMAGE_DATASETS:
            (_, self.channels, self.native_size,
             self.num_classes, self.mean, self.std) = IMAGE_DATASETS[self.name]
            self.image_size = input_size(args, self.native_size)
            self.splits = ("train", "test")
        else:
            raise ValueError(f"Unsupported image dataset: {self.name!r}")

    @property
    def info(self):
        return self.channels, self.image_size, self.num_classes

    def _load_latents(self):
        import h5py

        if self.args.task not in ("generation", "flow"):
            raise ValueError("ImageNet latents are for generation, not RGB classification")
        if augmentation_policy(self.args) != "none":
            raise ValueError("Precomputed latents require augmentation='none'")
        path = Path(getattr(self.args, "latent_path", None) or self.args.data_dir)
        if not path.is_file():
            raise FileNotFoundError(f"Set latent_path or data_dir to the precomputed H5 file: {path}")

        splits = []
        with h5py.File(path, "r") as f:
            for split in ("train", "val", "test"):
                has_latents = f"{split}_latents" in f
                has_labels = f"{split}_labels" in f
                if has_latents != has_labels:
                    raise ValueError(f"Incomplete H5 split: {split}")
                if has_latents:
                    splits.append(split)
        if "train" not in splits:
            raise ValueError("The H5 file must contain train_latents and train_labels")

        sets = {
            split: Latent(path, split, num_classes=LATENT_DATASETS[self.name])
            for split in splits
        }
        train = sets["train"]
        if any((data.channels, data.image_size) != (train.channels, train.image_size)
               for data in sets.values()):
            raise ValueError("H5 split shapes must agree")
        if input_size(self.args, train.image_size) != train.image_size:
            raise ValueError(f"H5 latents are {train.image_size}x{train.image_size}; no resizing is applied")
        if getattr(self.args, "in_chans", None) not in (None, train.channels):
            raise ValueError(f"H5 stores {train.stored_channels} posterior channels; "
                             f"set in_chans={train.channels}")
        return sets

    def transform(self, training):
        if self.is_latent:
            return None
        return build_transform(self.args, self.name, self.channels, self.native_size,
                               self.image_size, self.mean, self.std, training)

    def dataset(self, split, training=False, *, transform=None):
        if self.is_latent:
            if split not in self.splits:
                raise ValueError(f"H5 split {split!r} is not available")
            if transform is not None:
                raise ValueError("Precomputed latents do not use image transforms")
            return self._latents[split]

        if transform is None:
            transform = self.transform(training)
        return open_image_split(self.args, split, transform, dataset_name=self.name)

    def loader(self, dataset, device, generator=None, shuffle=False):
        if dataset is None:
            return None
        if generator is None and not shuffle:
            generator = torch.Generator().manual_seed(self.args.seed)
        return image_loader(self.args, dataset, device, generator, shuffle=shuffle)

    def _probe(self, dataset, device):
        size = getattr(self.args, "probe_size", 0)
        if not size or dataset is None:
            return None
        try:
            images, labels = zip(*(dataset[i] for i in range(min(size, len(dataset)))))
            return (torch.stack(images).to(device),
                    torch.stack([torch.as_tensor(y) for y in labels]).to(device))
        finally:
            if isinstance(dataset, Latent):
                dataset.close()

    def build_loaders(self, device, train_generator=None):
        train = self.dataset("train", training=True)
        val = self.dataset("val") if "val" in self.splits else None
        test = self.dataset("test") if "test" in self.splits else None
        if self.name == "imagenet" and train.class_to_idx != test.class_to_idx:
            raise ValueError("ImageNet train/ and val/ class mappings must match")
        probe = self._probe(test if test is not None else val, device)
        return (self.loader(train, device, train_generator, shuffle=True),
                self.loader(val, device), self.loader(test, device), probe, *self.info)

    def build_eval_loader(self, split, device):
        return self.loader(self.dataset(split), device), *self.info


# Compatibility helpers for evaluation scripts.
def image_transform(args, training, *, dataset_name=None):
    return VisionData(args, dataset_name=dataset_name).transform(training)


class ReferenceImages(Dataset):
    """Unaugmented official RGB images for generation metrics."""

    def __init__(self, dataset, data_dir, split, *, image_size=None):
        if dataset in LATENT_DATASETS:
            raise ValueError("FID requires decoded RGB images and a separate raw ImageNet reference")
        dataset_class, _, native_size, *_ = IMAGE_DATASETS[dataset]
        if split not in ("train", "val", "test"):
            raise ValueError(f"Unsupported reference split: {split!r}")
        size = native_size if image_size is None else image_size
        transform = transforms.PILToTensor()
        if dataset == "imagenet":
            transform = transforms.Compose([transforms.Lambda(partial(center_crop_arr, size=size)), transform])
            self.images = open_imagenet_split(data_dir, split, transform)
        else:
            if split not in ("train", "test"):
                raise ValueError(f"{dataset} only has train and test splits")
            if size != native_size:
                transform = transforms.Compose([transforms.Resize((size, size)), transform])
            self.images = dataset_class(data_dir, train=split == "train", transform=transform, download=True)

    def __len__(self):
        return len(self.images)

    def __getitem__(self, index):
        image, _ = self.images[index]
        return image.expand(3, -1, -1) if image.shape[0] == 1 else image
