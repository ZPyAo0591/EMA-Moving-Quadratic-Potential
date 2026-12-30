# Local multilayer perceptron for controlled classification experiments.
# Background paper (backpropagation): https://doi.org/10.1038/323533a0
# Implementation: https://github.com/ZPyAo0591/EMA-Moving-Quadratic-Potential
# PyTorch examples (reference): https://github.com/pytorch/examples

from torch import nn
from ..layers import ACTIVATIONS


class MLP(nn.Module):
    def __init__(self, image_size, in_channels, num_classes,
                 hidden_dims=(256, 256), activation="relu", spectral_norm=False):
        super().__init__()
        activation = activation or "relu"
        if activation not in ACTIVATIONS:
            raise ValueError(f"Unknown MLP activation: {activation}")
        if not hidden_dims or any(width < 1 for width in hidden_dims):
            raise ValueError("hidden_dims must contain positive widths")

        layers = [nn.Flatten()]
        width = in_channels * image_size ** 2
        for hidden in hidden_dims:
            layers.extend((nn.Linear(width, hidden), ACTIVATIONS[activation]()))
            width = hidden
        self.features = nn.Sequential(*layers)
        self.head = nn.Linear(width, num_classes)
        if spectral_norm:
            from torch.nn.utils.parametrizations import spectral_norm as normalize
            for layer in list(self.modules()):
                if isinstance(layer, nn.Linear):
                    normalize(layer)

    def forward(self, x):
        return self.head(self.features(x))
