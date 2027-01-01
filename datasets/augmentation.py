from functools import partial

from PIL import Image
import torch
from torchvision import transforms
from torchvision.transforms import InterpolationMode


AUGMENTATIONS = (
    "none", "standard", "cutout", "autoaugment", "randaugment",
    "trivialaugment", "augmix",
)


class Cutout:
    def __init__(self, length=16, holes=1):
        if length < 1 or holes < 1:
            raise ValueError("Cutout length and holes must be positive")
        self.length = length
        self.holes = holes

    def __call__(self, image):
        image = image.clone()
        h, w = image.shape[-2:]
        for _ in range(self.holes):
            y = torch.randint(h, ()).item() - self.length // 2
            x = torch.randint(w, ()).item() - self.length // 2
            image[..., max(0, y):min(h, y + self.length),
                  max(0, x):min(w, x + self.length)] = 0
        return image


def augmentation_policy(args):
    policy = getattr(args, "augmentation", None)
    if policy is None or policy == "auto":
        policy = "standard" if args.task == "classification" else "none"
    if policy not in AUGMENTATIONS:
        raise ValueError(f"Unsupported augmentation: {policy!r}")
    return policy


def interpolation_mode(args):
    mode = getattr(args, "interpolation", "bilinear")
    if mode not in ("nearest", "bilinear", "bicubic"):
        raise ValueError(f"Unsupported interpolation: {mode!r}")
    return InterpolationMode(mode)


def center_crop_arr(image, size):
    while min(image.size) >= 2 * size:
        image = image.resize(tuple(x // 2 for x in image.size), Image.Resampling.BOX)
    scale = size / min(image.size)
    image = image.resize(tuple(round(x * scale) for x in image.size), Image.Resampling.BICUBIC)
    left, top = (image.width - size) // 2, (image.height - size) // 2
    return image.crop((left, top, left + size, top + size))


def classification_policy(args, dataset_name, policy, interpolation):
    if policy == "autoaugment":
        name = getattr(args, "autoaugment_policy", None)
        name = name or ("imagenet" if dataset_name == "imagenet" else "cifar10")
        return transforms.AutoAugment(transforms.AutoAugmentPolicy(name), interpolation=interpolation)
    if policy == "randaugment":
        return transforms.RandAugment(
            num_ops=getattr(args, "randaugment_n", 2),
            magnitude=getattr(args, "randaugment_m", 9),
            interpolation=interpolation,
        )
    if policy == "trivialaugment":
        return transforms.TrivialAugmentWide(interpolation=interpolation)
    if policy == "augmix":
        # AugMix uses tensor affine operations, which do not support bicubic.
        if interpolation == InterpolationMode.BICUBIC:
            interpolation = InterpolationMode.BILINEAR
        return transforms.AugMix(
            severity=getattr(args, "augmix_severity", 3),
            interpolation=interpolation,
        )
    return None


def build_transform(args, dataset_name, channels, native_size, size, mean, std, training):
    policy = augmentation_policy(args) if training else "none"
    augment = policy != "none"
    generation = args.task in ("generation", "flow")
    interpolation = interpolation_mode(args)
    pipeline = []

    if generation:
        if policy not in ("none", "standard"):
            raise ValueError("Generation supports augmentation='none' or 'standard'")
        if dataset_name == "imagenet":
            pipeline.append(transforms.Lambda(partial(center_crop_arr, size=size)))
        if augment and channels == 3:
            pipeline.append(transforms.RandomHorizontalFlip(getattr(args, "horizontal_flip", 0.5)))
        if dataset_name != "imagenet" and size != native_size:
            pipeline.append(transforms.Resize((size, size), interpolation=interpolation))
        mean = std = (0.5,) * channels
        return transforms.Compose([*pipeline, transforms.ToTensor(), transforms.Normalize(mean, std)])

    if dataset_name == "imagenet":
        if augment:
            pipeline.append(transforms.RandomResizedCrop(
                size, scale=tuple(getattr(args, "crop_scale", (0.08, 1.0))),
                interpolation=interpolation,
            ))
        else:
            pipeline.extend([
                transforms.Resize(round(size / 0.875), interpolation=interpolation),
                transforms.CenterCrop(size),
            ])
    else:
        if augment and channels == 3:
            pipeline.append(transforms.RandomCrop(native_size, padding=getattr(args, "crop_padding", 4)))
        if size != native_size:
            pipeline.append(transforms.Resize((size, size), interpolation=interpolation))

    if augment:
        if channels == 3:
            pipeline.append(transforms.RandomHorizontalFlip(getattr(args, "horizontal_flip", 0.5)))
        if getattr(args, "rotation", 0):
            pipeline.append(transforms.RandomRotation(args.rotation, interpolation=interpolation))
        jitter = getattr(args, "color_jitter", 0)
        if jitter:
            if isinstance(jitter, (tuple, list)):
                pipeline.append(transforms.ColorJitter(*jitter))
            else:
                pipeline.append(transforms.ColorJitter(jitter, jitter, jitter))
        if channels == 1 and policy not in ("standard", "cutout"):
            raise ValueError("MNIST supports none, standard and cutout")
        advanced = classification_policy(args, dataset_name, policy, interpolation)
        if advanced is not None:
            pipeline.append(advanced)

    pipeline.extend([transforms.ToTensor(), transforms.Normalize(mean, std)])
    if policy == "cutout":
        pipeline.append(Cutout(getattr(args, "cutout_length", max(1, size // 2)),
                               getattr(args, "cutout_holes", 1)))
    if augment and getattr(args, "random_erasing", 0):
        pipeline.append(transforms.RandomErasing(p=args.random_erasing))
    return transforms.Compose(pipeline)
