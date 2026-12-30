from .language import LANGUAGE_DATASETS, build_language_eval_loader, build_language_loaders
from .vision import IMAGE_DATASETS, LATENT_DATASETS, ReferenceImages, VisionData


DATASETS = (*IMAGE_DATASETS, *LATENT_DATASETS, *LANGUAGE_DATASETS)


def checkpoint_augmentation(config):
    # Older image runs used the standard image policy, including flips for CIFAR generation.
    return config.get("augmentation", "none" if config["task"] == "language" else "standard")


def resolve_augmentation(args, saved_config):
    policy = getattr(args, "augmentation", None)
    if policy is not None and policy != "auto":
        return policy
    if saved_config is not None:
        return checkpoint_augmentation(saved_config)
    return "standard" if args.task == "classification" else "none"


def load_dataset(args, device, train_generator=None, *, split=None):
    """Load a training bundle or a clean evaluation split."""
    if args.dataset in IMAGE_DATASETS or args.dataset in LATENT_DATASETS:
        data = VisionData(args)
        if split is None:
            return data.build_loaders(device, train_generator)
        return data.build_eval_loader(split, device)

    if args.dataset in LANGUAGE_DATASETS:
        if split is None:
            return build_language_loaders(args)
        return build_language_eval_loader(args, split)

    raise ValueError(f"Unsupported dataset: {args.dataset!r}")


build_dataset = load_dataset


def build_eval_loader(args, split, device):
    return load_dataset(args, device, split=split)
