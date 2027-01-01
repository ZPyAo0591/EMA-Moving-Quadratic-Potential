# LeNet-style classifier; local ReLU-based adaptation, not the exact original LeNet-5.
# Paper: https://doi.org/10.1109/5.726791
# Implementation: https://github.com/ZPyAo0591/EMA-Moving-Quadratic-Potential
# PyTorch MNIST example (reference): https://github.com/pytorch/examples/tree/main/mnist

from torch import nn
from ..layers import ACTIVATIONS


class LeNet(nn.Module):
    def __init__(self, image_size, in_channels, num_classes, activation="relu", pool="max", spectral_norm=False):
        super().__init__()
        activation = activation or "relu"
        pools = {"max": nn.MaxPool2d, "avg": nn.AvgPool2d}
        act, pooling = ACTIVATIONS[activation], pools[pool]
        feature_size = (image_size // 2 - 4) // 2
        self.features = nn.Sequential(
            nn.Conv2d(in_channels, 6, 5, padding=2), act(), pooling(2),
            nn.Conv2d(6, 16, 5), act(), pooling(2),
            nn.Flatten(), nn.Linear(16 * feature_size ** 2, 120), act(),
            nn.Linear(120, 84), act(),
        )
        self.head = nn.Linear(84, num_classes)
        if spectral_norm:
            from torch.nn.utils.parametrizations import spectral_norm as normalize
            for layer in list(self.modules()):
                if isinstance(layer, (nn.Conv2d, nn.Linear)):
                    normalize(layer)

    def forward(self, x):
        return self.head(self.features(x))
