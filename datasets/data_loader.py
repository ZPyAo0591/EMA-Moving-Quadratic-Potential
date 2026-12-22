from .language import LANGUAGE_DATASETS, build_language_eval_loader, build_language_loaders
from .vision import IMAGE_DATASETS, ReferenceImages, build_image_eval_loader, build_image_loaders


def _load_images(dataset_name, args, device, train_generator, split):
    if split is None:
        return build_image_loaders(args, device, train_generator, dataset_name=dataset_name)
    return build_image_eval_loader(args, split, device, dataset_name=dataset_name)


def _load_language(dataset_name, args, split):
    if split is None:
        return build_language_loaders(args, dataset_name=dataset_name)
    return build_language_eval_loader(args, split, dataset_name=dataset_name)


def load_mnist(args, device, train_generator=None, *, split=None):
    return _load_images("mnist", args, device, train_generator, split)


def load_cifar10(args, device, train_generator=None, *, split=None):
    return _load_images("cifar10", args, device, train_generator, split)


def load_cifar100(args, device, train_generator=None, *, split=None):
    return _load_images("cifar100", args, device, train_generator, split)


def load_text(args, *, split=None):
    return _load_language("text", args, split)


def load_ptb(args, *, split=None):
    return _load_language("ptb", args, split)


def load_wikitext2(args, *, split=None):
    return _load_language("wikitext2", args, split)


def load_wikitext103(args, *, split=None):
    return _load_language("wikitext103", args, split)


def checkpoint_augmentation(config):
    # Older image runs used the standard image policy, including flips for CIFAR generation.
    return config.get("augmentation", "none" if config["task"] == "language" else "standard")


def resolve_augmentation(args, saved_config):
    if args.augmentation is not None:
        return args.augmentation
    if saved_config is not None:
        return checkpoint_augmentation(saved_config)
    return "standard" if args.task == "classification" else "none"


def load_dataset(args, device, train_generator=None, *, split=None):
    """Load the training bundle, or just the requested validation/test split."""
    if args.dataset == "mnist":
        return load_mnist(args, device, train_generator, split=split)
    if args.dataset == "cifar10":
        return load_cifar10(args, device, train_generator, split=split)
    if args.dataset == "cifar100":
        return load_cifar100(args, device, train_generator, split=split)
    if args.dataset == "text":
        return load_text(args, split=split)
    if args.dataset == "ptb":
        return load_ptb(args, split=split)
    if args.dataset == "wikitext2":
        return load_wikitext2(args, split=split)
    if args.dataset == "wikitext103":
        return load_wikitext103(args, split=split)
    raise ValueError(f"Unsupported dataset: {args.dataset!r}")


build_dataset = load_dataset


def build_eval_loader(args, split, device):
    return load_dataset(args, device, split=split)
