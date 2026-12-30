# ResNet for CIFAR (small-image stem).
# Architecture paper: https://arxiv.org/abs/1512.03385
# Direct code source: https://github.com/ZPyAo0591/SGDF-Optimizer
# Upstream experiment reference: https://github.com/juntang-zhuang/Adabelief-Optimizer/tree/update_0.2.0/PyTorch_Experiments/classification_cifar10
# SGDF paper: https://arxiv.org/abs/2311.02818
# AdaBelief paper: https://arxiv.org/abs/2010.07468

import torch.nn as nn
import torch.nn.functional as F
from ..layers import ACTIVATIONS


class BasicBlock(nn.Module):
    expansion = 1

    def __init__(self, in_planes, planes, stride=1, activation=None):
        super(BasicBlock, self).__init__()
        self.activation = ACTIVATIONS[activation or 'relu']()
        self.conv1 = nn.Conv2d(in_planes, planes, kernel_size=3, stride=stride, padding=1,
                               bias=False)
        self.bn1 = nn.BatchNorm2d(planes)
        self.conv2 = nn.Conv2d(planes, planes, kernel_size=3, stride=1, padding=1, bias=False)
        self.bn2 = nn.BatchNorm2d(planes)

        self.shortcut = nn.Sequential()
        if stride != 1 or in_planes != self.expansion * planes:
            self.shortcut = nn.Sequential(
                nn.Conv2d(in_planes, self.expansion * planes, kernel_size=1, stride=stride,
                          bias=False),
                nn.BatchNorm2d(self.expansion * planes)
            )

    def forward(self, x):
        out = self.activation(self.bn1(self.conv1(x)))
        out = self.bn2(self.conv2(out))
        out += self.shortcut(x)
        out = self.activation(out)
        return out


class Bottleneck(nn.Module):
    expansion = 4

    def __init__(self, in_planes, planes, stride=1, activation=None):
        super(Bottleneck, self).__init__()
        self.activation = ACTIVATIONS[activation or 'relu']()
        self.conv1 = nn.Conv2d(in_planes, planes, kernel_size=1, bias=False)
        self.bn1 = nn.BatchNorm2d(planes)
        self.conv2 = nn.Conv2d(planes, planes, kernel_size=3, stride=stride, padding=1, bias=False)
        self.bn2 = nn.BatchNorm2d(planes)
        self.conv3 = nn.Conv2d(planes, self.expansion * planes, kernel_size=1, bias=False)
        self.bn3 = nn.BatchNorm2d(self.expansion * planes)

        self.shortcut = nn.Sequential()
        if stride != 1 or in_planes != self.expansion * planes:
            self.shortcut = nn.Sequential(
                nn.Conv2d(in_planes, self.expansion * planes, kernel_size=1, stride=stride,
                          bias=False),
                nn.BatchNorm2d(self.expansion * planes)
            )

    def forward(self, x):
        out = self.activation(self.bn1(self.conv1(x)))
        out = self.activation(self.bn2(self.conv2(out)))
        out = self.bn3(self.conv3(out))
        out += self.shortcut(x)
        out = self.activation(out)
        return out


class ResNet(nn.Module):
    def __init__(self, block, num_blocks, num_classes=10, in_channels=3, activation=None):
        super(ResNet, self).__init__()
        self.activation = ACTIVATIONS[activation or 'relu']()
        self.activation_name = activation
        self.in_planes = 64

        self.conv1 = nn.Conv2d(in_channels, 64, kernel_size=3, stride=1, padding=1, bias=False)
        self.bn1 = nn.BatchNorm2d(64)
        self.layer1 = self._make_layer(block, 64, num_blocks[0], stride=1)
        self.layer2 = self._make_layer(block, 128, num_blocks[1], stride=2)
        self.layer3 = self._make_layer(block, 256, num_blocks[2], stride=2)
        self.layer4 = self._make_layer(block, 512, num_blocks[3], stride=2)
        self.linear = nn.Linear(512 * block.expansion, num_classes)

    def _make_layer(self, block, planes, num_blocks, stride):
        strides = [stride] + [1] * (num_blocks - 1)
        layers = []
        for stride in strides:
            layers.append(block(self.in_planes, planes, stride, activation=self.activation_name))
            self.in_planes = planes * block.expansion
        return nn.Sequential(*layers)

    def forward(self, x):
        out = self.activation(self.bn1(self.conv1(x)))
        out = self.layer1(out)
        out = self.layer2(out)
        out = self.layer3(out)
        out = self.layer4(out)
        return self.linear(F.avg_pool2d(out, out.shape[-2:]).flatten(1))


def ResNet18(num_classes=10, in_channels=3, activation=None):
    return ResNet(BasicBlock, [2, 2, 2, 2], num_classes, in_channels, activation=activation)


def ResNet34(num_classes=10, in_channels=3, activation=None):
    return ResNet(BasicBlock, [3, 4, 6, 3], num_classes, in_channels, activation=activation)


def ResNet50(num_classes=10, in_channels=3, activation=None):
    return ResNet(Bottleneck, [3, 4, 6, 3], num_classes, in_channels, activation=activation)


def ResNet101(num_classes=10, in_channels=3, activation=None):
    return ResNet(Bottleneck, [3, 4, 23, 3], num_classes, in_channels, activation=activation)


def ResNet152(num_classes=10, in_channels=3, activation=None):
    return ResNet(Bottleneck, [3, 8, 36, 3], num_classes, in_channels, activation=activation)
