from copy import copy

import torch
from torch.utils.data import DataLoader, Dataset, Subset
from torchvision import datasets, transforms


IMAGE_DATASETS = {
    "mnist": (datasets.MNIST, 1, 28, 10, (0.1307,), (0.3081,)),
    "cifar10": (datasets.CIFAR10, 3, 32, 10, (0.4914, 0.4822, 0.4465), (0.2470, 0.2435, 0.2616)),
    "cifar100": (datasets.CIFAR100, 3, 32, 100, (0.5071, 0.4867, 0.4408), (0.2675, 0.2565, 0.2761)),
}


def image_transform(args, training, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    _, channels, image_size, _, mean, std = IMAGE_DATASETS[dataset_name]
    if args.task in ("generation", "flow"):
        mean = std = (0.5,) * channels

    pipeline = []
    if training and channels == 3 and args.augmentation == "standard":
        if args.task == "classification":
            pipeline.append(transforms.RandomCrop(image_size, padding=4))
        pipeline.append(transforms.RandomHorizontalFlip())
    input_size = getattr(args, "input_size", None)
    if input_size is not None and input_size != image_size:
        pipeline.append(transforms.Resize((input_size, input_size)))
    return transforms.Compose([*pipeline, transforms.ToTensor(), transforms.Normalize(mean, std)])


def open_image_split(args, split, transform, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    dataset_class = IMAGE_DATASETS[dataset_name][0]
    return dataset_class(args.data_dir, train=split == "train", transform=transform, download=True)


def validation_indices(train_size, val_size, split_seed):
    if not 0 <= val_size < train_size:
        raise ValueError("--val_size must be smaller than the training set")
    generator = torch.Generator().manual_seed(split_seed)
    return torch.randperm(train_size, generator=generator).tolist()


def image_loader(args, dataset, device, generator, shuffle=False):
    return DataLoader(
        dataset, batch_size=args.batch_size, shuffle=shuffle, num_workers=args.num_workers,
        pin_memory=device.type == "cuda", generator=generator,
    )


def build_image_loaders(args, device, train_generator, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    train_transform = image_transform(args, training=True, dataset_name=dataset_name)
    clean_transform = image_transform(args, training=False, dataset_name=dataset_name)
    train_set = open_image_split(args, "train", train_transform, dataset_name=dataset_name)
    test_set = open_image_split(args, "test", clean_transform, dataset_name=dataset_name)
    indices = validation_indices(len(train_set), args.val_size, args.split_seed)

    eval_generator = torch.Generator().manual_seed(args.split_seed)
    val_loader, val_set = None, None
    if args.val_size:
        clean_train = copy(train_set)
        clean_train.transform = clean_transform
        val_set = Subset(clean_train, indices[:args.val_size])
        val_loader = image_loader(args, val_set, device, eval_generator)

    train_loader = image_loader(
        args, Subset(train_set, indices[args.val_size:]), device, train_generator, shuffle=True
    )
    test_loader = image_loader(args, test_set, device, eval_generator)

    probe = None
    if args.probe_size:
        source = val_set if val_set is not None else test_set
        images, labels = zip(*(source[i] for i in range(min(args.probe_size, len(source)))))
        probe = torch.stack(images).to(device), torch.tensor(labels, device=device)

    _, channels, image_size, num_classes, _, _ = IMAGE_DATASETS[dataset_name]
    return train_loader, val_loader, test_loader, probe, channels, getattr(args, "input_size", None) or image_size, num_classes


def build_image_eval_loader(args, split, device, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    transform = image_transform(args, training=False, dataset_name=dataset_name)
    if split == "test":
        dataset = open_image_split(args, "test", transform, dataset_name=dataset_name)
    elif split == "val":
        if not args.val_size:
            raise ValueError("The checkpoint configuration has no image validation split")
        train_set = open_image_split(args, "train", transform, dataset_name=dataset_name)
        indices = validation_indices(len(train_set), args.val_size, args.split_seed)
        dataset = Subset(train_set, indices[:args.val_size])
    else:
        raise ValueError(f"Unknown image evaluation split: {split}")

    generator = torch.Generator().manual_seed(args.split_seed)
    _, channels, image_size, num_classes, _, _ = IMAGE_DATASETS[dataset_name]
    return image_loader(args, dataset, device, generator), channels, getattr(args, "input_size", None) or image_size, num_classes


class ReferenceImages(Dataset):
    """Unaugmented official RGB images for generation metrics."""

    def __init__(self, dataset, data_dir, split, *, image_size=None):
        dataset_class, _, native_size, *_ = IMAGE_DATASETS[dataset]
        transform = transforms.PILToTensor()
        if image_size is not None and image_size != native_size:
            transform = transforms.Compose([transforms.Resize((image_size, image_size)), transform])
        self.images = dataset_class(
            data_dir, train=split == "train", transform=transform, download=True
        )

    def __len__(self):
        return len(self.images)

    def __getitem__(self, index):
        image, _ = self.images[index]
        return image.expand(3, -1, -1) if image.shape[0] == 1 else image
