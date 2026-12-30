# ConvNeXt-T: TorchVision implementation, with a small-image stem for CIFAR.
# Paper: https://arxiv.org/abs/2201.03545
# Official paper repository: https://github.com/facebookresearch/ConvNeXt
# Implementation: https://github.com/pytorch/vision/blob/main/torchvision/models/convnext.py

from torch import nn
from ..layers import replace_activation


def ConvNeXt_Tiny(in_channels=3, num_classes=10, stem="cifar", drop_path=0.1, activation=None):
    """Torchvision ConvNeXt-T, initialized from scratch."""
    from torchvision.models import convnext_tiny

    if stem not in ("cifar", "imagenet"):
        raise ValueError(f"Unknown ConvNeXt stem: {stem}")
    if not 0.0 <= drop_path < 1.0:
        raise ValueError("drop_path must be in [0, 1)")

    model = convnext_tiny(
        weights=None,
        num_classes=num_classes,
        stochastic_depth_prob=drop_path,
    )
    if stem == "cifar" or in_channels != 3:
        old = model.features[0][0]
        stride = 2 if stem == "cifar" else 4
        conv = nn.Conv2d(in_channels, old.out_channels, stride, stride=stride)
        nn.init.trunc_normal_(conv.weight, std=0.02)
        nn.init.zeros_(conv.bias)
        model.features[0][0] = conv

    return replace_activation(model, activation)
