import os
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


def imagenet_root(data_dir):
    root = Path(data_dir)
    if (root / "train").is_dir():
        return root
    if (root / "imagenet" / "train").is_dir():
        return root / "imagenet"
    raise FileNotFoundError(f"Expected ImageNet train/ and val/ folders under {root} or {root / 'imagenet'}")


def open_image_split(args, split, transform, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    dataset_class = IMAGE_DATASETS[dataset_name][0]
    if dataset_name == "imagenet":
        if split not in ("train", "val", "test"):
            raise ValueError(f"Unsupported image split: {split!r}")
        directory = imagenet_root(args.data_dir) / ("train" if split == "train" else "val")
        return dataset_class(str(directory), transform=transform)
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
            root = imagenet_root(data_dir) / ("train" if split == "train" else "val")
            self.images = dataset_class(str(root), transform=transform)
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
