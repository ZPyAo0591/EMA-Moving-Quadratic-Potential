# VGG for CIFAR (small-image classifier).
# Architecture paper: https://arxiv.org/abs/1409.1556
# Direct code source: https://github.com/ZPyAo0591/SGDF-Optimizer
# Upstream experiment reference: https://github.com/juntang-zhuang/Adabelief-Optimizer/tree/update_0.2.0/PyTorch_Experiments/classification_cifar10
# SGDF paper: https://arxiv.org/abs/2311.02818
# AdaBelief paper: https://arxiv.org/abs/2010.07468
# Additional implementation reference: https://github.com/pytorch/vision

import math

import torch.nn as nn
from ..layers import ACTIVATIONS

__all__ = [
    'VGG', 'vgg11', 'vgg11_bn', 'vgg13', 'vgg13_bn', 'vgg16', 'vgg16_bn',
    'vgg19_bn', 'vgg19',
]


class VGG(nn.Module):
    '''
    VGG model
    '''
    def __init__(self, features, num_classes=10, activation=None):
        super(VGG, self).__init__()
        self.features = features
        self.classifier = nn.Sequential(
            nn.Dropout(),
            nn.Linear(512, 512),
            nn.ReLU(True) if activation is None else ACTIVATIONS[activation](),
            nn.Dropout(),
            nn.Linear(512, 512),
            nn.ReLU(True) if activation is None else ACTIVATIONS[activation](),
            nn.Linear(512, num_classes),
        )
         # Initialize weights
        for m in self.modules():
            if isinstance(m, nn.Conv2d):
                n = m.kernel_size[0] * m.kernel_size[1] * m.out_channels
                m.weight.data.normal_(0, math.sqrt(2. / n))
                m.bias.data.zero_()


    def forward(self, x):
        x = self.features(x)
        x = nn.functional.adaptive_avg_pool2d(x, 1).flatten(1)
        x = self.classifier(x)
        return x


def make_layers(cfg, batch_norm=False, in_channels=3, activation=None):
    layers = []
    for v in cfg:
        if v == 'M':
            layers += [nn.MaxPool2d(kernel_size=2, stride=2, ceil_mode=True)]
        else:
            conv2d = nn.Conv2d(in_channels, v, kernel_size=3, padding=1)
            if batch_norm:
                layers += [conv2d, nn.BatchNorm2d(v), nn.ReLU(inplace=True) if activation is None else ACTIVATIONS[activation]()]
            else:
                layers += [conv2d, nn.ReLU(inplace=True) if activation is None else ACTIVATIONS[activation]()]
            in_channels = v
    return nn.Sequential(*layers)


cfg = {
    'A': [64, 'M', 128, 'M', 256, 256, 'M', 512, 512, 'M', 512, 512, 'M'],
    'B': [64, 64, 'M', 128, 128, 'M', 256, 256, 'M', 512, 512, 'M', 512, 512, 'M'],
    'D': [64, 64, 'M', 128, 128, 'M', 256, 256, 256, 'M', 512, 512, 512, 'M', 512, 512, 512, 'M'],
    'E': [64, 64, 'M', 128, 128, 'M', 256, 256, 256, 256, 'M', 512, 512, 512, 512, 'M',
          512, 512, 512, 512, 'M'],
}


def vgg11(num_classes=10, in_channels=3, activation=None):
    """VGG 11-layer model (configuration "A")"""
    return VGG(make_layers(cfg['A'], in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg11_bn(num_classes=10, in_channels=3, activation=None):
    """VGG 11-layer model (configuration "A") with batch normalization"""
    return VGG(make_layers(cfg['A'], batch_norm=True, in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg13(num_classes=10, in_channels=3, activation=None):
    """VGG 13-layer model (configuration "B")"""
    return VGG(make_layers(cfg['B'], in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg13_bn(num_classes=10, in_channels=3, activation=None):
    """VGG 13-layer model (configuration "B") with batch normalization"""
    return VGG(make_layers(cfg['B'], batch_norm=True, in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg16(num_classes=10, in_channels=3, activation=None):
    """VGG 16-layer model (configuration "D")"""
    return VGG(make_layers(cfg['D'], in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg16_bn(num_classes=10, in_channels=3, activation=None):
    """VGG 16-layer model (configuration "D") with batch normalization"""
    return VGG(make_layers(cfg['D'], batch_norm=True, in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg19(num_classes=10, in_channels=3, activation=None):
    """VGG 19-layer model (configuration "E")"""
    return VGG(make_layers(cfg['E'], in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)


def vgg19_bn(num_classes=10, in_channels=3, activation=None):
    """VGG 19-layer model (configuration 'E') with batch normalization"""
    return VGG(make_layers(cfg['E'], batch_norm=True, in_channels=in_channels, activation=activation), num_classes=num_classes, activation=activation)
