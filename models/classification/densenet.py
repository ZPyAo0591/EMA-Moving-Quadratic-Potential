# DenseNet for CIFAR (small-image stem).
# Architecture paper: https://arxiv.org/abs/1608.06993
# Direct code source: https://github.com/ZPyAo0591/SGDF-Optimizer
# Upstream experiment reference: https://github.com/juntang-zhuang/Adabelief-Optimizer/tree/update_0.2.0/PyTorch_Experiments/classification_cifar10
# SGDF paper: https://arxiv.org/abs/2311.02818
# AdaBelief paper: https://arxiv.org/abs/2010.07468

import math

import torch
import torch.nn as nn
import torch.nn.functional as F
from ..layers import ACTIVATIONS, replace_activation


class Bottleneck(nn.Module):
    def __init__(self, in_planes, growth_rate, activation=None):
        super(Bottleneck, self).__init__()
        self.activation = ACTIVATIONS[activation or 'relu']()
        self.bn1 = nn.BatchNorm2d(in_planes)
        self.conv1 = nn.Conv2d(in_planes, 4 * growth_rate, kernel_size=1, bias=False)
        self.bn2 = nn.BatchNorm2d(4 * growth_rate)
        self.conv2 = nn.Conv2d(4 * growth_rate, growth_rate, kernel_size=3, padding=1, bias=False)

    def forward(self, x):
        out = self.conv1(self.activation(self.bn1(x)))
        out = self.conv2(self.activation(self.bn2(out)))
        out = torch.cat([out, x], 1)
        return out


class Transition(nn.Module):
    def __init__(self, in_planes, out_planes, activation=None):
        super(Transition, self).__init__()
        self.activation = ACTIVATIONS[activation or 'relu']()
        self.bn = nn.BatchNorm2d(in_planes)
        self.conv = nn.Conv2d(in_planes, out_planes, kernel_size=1, bias=False)

    def forward(self, x):
        out = self.conv(self.activation(self.bn(x)))
        out = F.avg_pool2d(out, 2)
        return out


class DenseNet(nn.Module):
    def __init__(self, block, nblocks, growth_rate=12, reduction=0.5, num_classes=10, in_channels=3, activation=None):
        super(DenseNet, self).__init__()
        self.activation = ACTIVATIONS[activation or 'relu']()
        self.activation_name = activation
        self.growth_rate = growth_rate

        num_planes = 2 * growth_rate
        self.conv1 = nn.Conv2d(in_channels, num_planes, kernel_size=3, padding=1, bias=False)

        self.dense1 = self._make_dense_layers(block, num_planes, nblocks[0])
        num_planes += nblocks[0] * growth_rate
        out_planes = int(math.floor(num_planes * reduction))
        self.trans1 = Transition(num_planes, out_planes, activation=activation)
        num_planes = out_planes

        self.dense2 = self._make_dense_layers(block, num_planes, nblocks[1])
        num_planes += nblocks[1] * growth_rate
        out_planes = int(math.floor(num_planes * reduction))
        self.trans2 = Transition(num_planes, out_planes, activation=activation)
        num_planes = out_planes

        self.dense3 = self._make_dense_layers(block, num_planes, nblocks[2])
        num_planes += nblocks[2] * growth_rate
        out_planes = int(math.floor(num_planes * reduction))
        self.trans3 = Transition(num_planes, out_planes, activation=activation)
        num_planes = out_planes

        self.dense4 = self._make_dense_layers(block, num_planes, nblocks[3])
        num_planes += nblocks[3] * growth_rate

        self.bn = nn.BatchNorm2d(num_planes)
        self.linear = nn.Linear(num_planes, num_classes)

    def _make_dense_layers(self, block, in_planes, nblock):
        layers = []
        for i in range(nblock):
            layers.append(block(in_planes, self.growth_rate, activation=self.activation_name))
            in_planes += self.growth_rate
        return nn.Sequential(*layers)

    def forward(self, x):
        out = self.conv1(x)
        out = self.trans1(self.dense1(out))
        out = self.trans2(self.dense2(out))
        out = self.trans3(self.dense3(out))
        out = self.dense4(out)
        out = self.activation(self.bn(out))
        return self.linear(F.avg_pool2d(out, out.shape[-2:]).flatten(1))


def DenseNet121(num_classes=10, in_channels=3, activation=None):
    return DenseNet(Bottleneck, [6, 12, 24, 16], growth_rate=32, num_classes=num_classes, in_channels=in_channels, activation=activation)


def DenseNet169(num_classes=10, in_channels=3, activation=None):
    return DenseNet(Bottleneck, [6, 12, 32, 32], growth_rate=32, num_classes=num_classes, in_channels=in_channels, activation=activation)


def DenseNet201(num_classes=10, in_channels=3, activation=None):
    return DenseNet(Bottleneck, [6, 12, 48, 32], growth_rate=32, num_classes=num_classes, in_channels=in_channels, activation=activation)


def DenseNet161(num_classes=10, in_channels=3, activation=None):
    return DenseNet(Bottleneck, [6, 12, 36, 24], growth_rate=48, num_classes=num_classes, in_channels=in_channels, activation=activation)


def DenseNet121K12(num_classes=10, in_channels=3, activation=None):
    return DenseNet(Bottleneck, [6, 12, 24, 16], growth_rate=12, num_classes=num_classes, in_channels=in_channels, activation=activation)

class ImageNetDenseNet(nn.Module):
    """Keep TorchVision's features and classifier, with a selected final activation."""
    def __init__(self, model, activation):
        super().__init__()
        self.features = replace_activation(model.features, activation)
        self.classifier = model.classifier
        self.activation = ACTIVATIONS[activation]()

    def forward(self, x):
        x = self.activation(self.features(x))
        x = F.adaptive_avg_pool2d(x, (1, 1)).flatten(1)
        return self.classifier(x)
