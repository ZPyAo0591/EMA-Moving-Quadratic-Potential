# Time-conditioned U-Net for Flow Matching; local adaptation of g4vrel/CFM.
# U-Net paper: https://arxiv.org/abs/1505.04597
# Flow Matching paper: https://arxiv.org/abs/2210.02747
# Implementation reference: https://github.com/g4vrel/CFM/tree/master/unet
# Flow Matching Guide and Code: https://arxiv.org/abs/2412.06264
# Official Flow Matching library: https://github.com/facebookresearch/flow_matching

import math
import torch
from torch import nn
from torch.nn import functional as F
from ..layers import ACTIVATIONS


class SpatialAttention(nn.Module):
    def __init__(self, channels, groups, num_heads):
        super().__init__()
        self.num_heads = num_heads
        self.head_dim = channels // num_heads
        self.norm = nn.GroupNorm(groups, channels)
        self.qkv = nn.Conv2d(channels, 3 * channels, 1)
        self.proj = nn.Conv2d(channels, channels, 1)

    def forward(self, x):
        batch, channels, height, width = x.shape
        qkv = self.qkv(self.norm(x))
        qkv = qkv.reshape(batch, 3, self.num_heads, self.head_dim, height * width)
        q, k, v = qkv.transpose(-2, -1).unbind(dim=1)
        attended = F.scaled_dot_product_attention(q, k, v)
        attended = attended.transpose(-2, -1).reshape(batch, channels, height, width)
        return (x + self.proj(attended)) / math.sqrt(2)


class TimeResidualBlock(nn.Module):
    def __init__(self, in_channels, out_channels, time_dim, groups, dropout, num_heads=None, activation=None):
        super().__init__()
        self.activation = ACTIVATIONS[activation or 'silu']()
        self.input_norm = nn.GroupNorm(groups, in_channels)
        self.input_conv = nn.Conv2d(in_channels, out_channels, 3, padding=1)
        self.time_proj = nn.Sequential(ACTIVATIONS[activation or 'silu'](), nn.Linear(time_dim, 2 * out_channels))
        self.output_norm = nn.GroupNorm(groups, out_channels)
        self.dropout = nn.Dropout(dropout)
        self.output_conv = nn.Conv2d(out_channels, out_channels, 3, padding=1)
        self.skip = nn.Identity() if in_channels == out_channels else nn.Conv2d(in_channels, out_channels, 1)
        self.attention = nn.Identity() if num_heads is None else SpatialAttention(out_channels, groups, num_heads)

    def forward(self, x, time):
        h = self.input_conv(self.activation(self.input_norm(x)))
        scale, shift = self.time_proj(time)[:, :, None, None].chunk(2, dim=1)
        h = self.output_norm(h) * (1 + scale) + shift
        h = self.output_conv(self.dropout(self.activation(h)))
        return self.attention((self.skip(x) + h) / math.sqrt(2))


class UNet(nn.Module):
    def __init__(self, in_channels=None, image_size=32, model_channels=128, *, channel_mult=None,
                 attention_levels=None, groups=32, num_heads=4, dropout=0.0, channels=None, num_classes=0, drop_label_prob=0.0,
                 activation=None):
        super().__init__()
        if in_channels is None:
            in_channels = 3 if channels is None else channels
        elif channels is not None and channels != in_channels:
            raise ValueError("channels and in_channels must match")

        if channel_mult is None:
            channel_mult = (1, 2, 2, 2) if image_size % 8 == 0 else (1, 2, 2)

        if not channel_mult or channel_mult[0] != 1 or min(channel_mult) < 1:
            raise ValueError("channel_mult must start with 1 and use positive multipliers")
        if image_size < 1 or image_size % (2 ** (len(channel_mult) - 1)):
            raise ValueError("image_size must be divisible by the total downsampling factor")
        if groups < 1 or num_heads < 1 or model_channels < 2:
            raise ValueError("groups and num_heads must be positive, and model_channels must be at least 2")

        widths = tuple(model_channels * multiplier for multiplier in channel_mult)

        if attention_levels is None:
            attention_levels = tuple(level for level in (1, 2) if level < len(widths))

        if any(level < 0 or level >= len(widths) for level in attention_levels):
            raise ValueError("attention_levels must index existing U-Net levels")
        if any(width % groups for width in widths):
            raise ValueError("Each level width must be divisible by groups")
        if any(widths[level] % num_heads for level in (*attention_levels, len(widths) - 1)):
            raise ValueError("Each attention width must be divisible by num_heads")

        self.image_size = image_size
        self.model_channels = model_channels
        self.num_classes = num_classes
        self.drop_label_prob = drop_label_prob
        assert num_classes >= 0 and 0.0 <= drop_label_prob <= 1.0
        assert num_classes > 0 or drop_label_prob == 0.0

        time_dim = 4 * model_channels
        self.stem = nn.Conv2d(in_channels, widths[0], 3, padding=1)
        self.time_embed = nn.Sequential(nn.Linear(model_channels, time_dim), ACTIVATIONS[activation or 'silu'](), nn.Linear(time_dim, time_dim))

        if num_classes > 0:
            self.label_emb = nn.Embedding(num_classes + int(drop_label_prob > 0), time_dim)

        self.encoder = nn.ModuleList()
        self.decoder = nn.ModuleList()
        self.downsample = nn.ModuleList()
        self.upsample = nn.ModuleList()

        for level, width in enumerate(widths):
            heads = num_heads if level in attention_levels else None

            self.encoder.append(nn.ModuleList(
                TimeResidualBlock(width, width, time_dim, groups, dropout, heads, activation=activation) for _ in range(2)
            ))
            self.decoder.append(nn.ModuleList(
                TimeResidualBlock(2 * width, width, time_dim, groups, dropout, heads, activation=activation) for _ in range(2)
            ))

            if level + 1 < len(widths):
                next_width = widths[level + 1]
                self.downsample.append(nn.Conv2d(width, next_width, 3, stride=2, padding=1))
                self.upsample.append(nn.Sequential(nn.Upsample(scale_factor=2, mode="nearest"), nn.Conv2d(next_width, width, 3, padding=1)))

        deepest = widths[-1]
        self.middle = nn.ModuleList([
            TimeResidualBlock(deepest, deepest, time_dim, groups, dropout, num_heads, activation=activation),
            TimeResidualBlock(deepest, deepest, time_dim, groups, dropout, activation=activation),
        ])

        self.final = nn.Sequential(nn.GroupNorm(groups, 2 * widths[0]), ACTIVATIONS[activation or 'silu'](), nn.Conv2d(2 * widths[0], in_channels, 3, padding=1))

    def embed_time(self, t):
        half = self.model_channels // 2
        index = torch.arange(half, device=t.device, dtype=torch.float32)
        freqs = torch.exp(index * (-math.log(10000) / half))
        phases = t.float()[:, None] * freqs
        features = torch.cat((phases.sin(), phases.cos()), dim=-1)

        if self.model_channels % 2:
            features = F.pad(features, (0, 1))

        return self.time_embed(features.to(self.time_embed[0].weight.dtype))

    def token_drop(self, y):
        drop_ids = torch.rand(y.shape[0], device=y.device) < self.drop_label_prob
        return torch.where(drop_ids, self.num_classes, y)

    def forward(self, x, t, y=None):
        if x.ndim != 4 or x.shape[-2:] != (self.image_size, self.image_size):
            raise ValueError(f"Expected x with shape (batch, channels, {self.image_size}, {self.image_size})")
        if t.shape != (x.shape[0],):
            raise ValueError("Expected one continuous timestep per image")

        assert (y is not None) == (self.num_classes > 0), "Specify y only for class-conditional UNet"
        time = self.embed_time(t)
        if self.num_classes > 0:
            assert y.shape == (x.shape[0],)
            if self.training and self.drop_label_prob > 0:
                y = self.token_drop(y)
            time = time + self.label_emb(y)

        stem = self.stem(x)
        h = stem
        skips = []

        for level, blocks in enumerate(self.encoder):
            for block in blocks:
                h = block(h, time)
                skips.append(h)

            if level < len(self.downsample):
                h = self.downsample[level](h)

        for block in self.middle:
            h = block(h, time)

        for level in reversed(range(len(self.decoder))):
            for block in self.decoder[level]:
                h = block(torch.cat((h, skips.pop()), dim=1), time)

            if level:
                h = self.upsample[level - 1](h)

        return self.final(torch.cat((h, stem), dim=1))



#################################################################################
#                                  UNet Configs                                 #
#################################################################################

def _unet_at_size(size, **kwargs):
    if kwargs.pop("image_size", size) != size:
        raise ValueError(f"This U-Net preset requires image_size={size}")
    return UNet(image_size=size, **kwargs)


def UNet_28(**kwargs):
    kwargs.setdefault("channel_mult", (1, 2, 2))
    kwargs.setdefault("attention_levels", (1, 2))
    return _unet_at_size(28, **kwargs)


def UNet_32(**kwargs):
    kwargs.setdefault("channel_mult", (1, 2, 2, 2))
    kwargs.setdefault("attention_levels", (1, 2))
    return _unet_at_size(32, **kwargs)


def UNet_64(**kwargs):
    kwargs.setdefault("channel_mult", (1, 1, 2, 2, 2))
    kwargs.setdefault("attention_levels", (2, 3))
    return _unet_at_size(64, **kwargs)


def UNet_128(**kwargs):
    kwargs.setdefault("channel_mult", (1, 1, 1, 2, 2, 2))
    kwargs.setdefault("attention_levels", (3, 4))
    return _unet_at_size(128, **kwargs)


def UNet_256(**kwargs):
    kwargs.setdefault("channel_mult", (1, 1, 1, 1, 2, 2, 2))
    kwargs.setdefault("attention_levels", (4, 5))
    return _unet_at_size(256, **kwargs)


UNet28, UNet32, UNet64, UNet128, UNet256 = UNet_28, UNet_32, UNet_64, UNet_128, UNet_256
UNet_models = {"UNet-28": UNet_28, "UNet-32": UNet_32, "UNet-64": UNet_64, "UNet-128": UNet_128, "UNet-256": UNet_256}


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    model = UNet_32(in_channels=3).to(device)
    x = torch.randn(2, 3, 32, 32, device=device)
    t = torch.rand(2, device=device)
    y = model(x, t)

    print(f"x.shape: {x.shape}, y.shape: {y.shape}")