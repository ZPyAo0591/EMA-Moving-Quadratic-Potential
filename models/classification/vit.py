# Vision Transformer: timm implementation with configurable patch size and DropPath.
# Paper: https://arxiv.org/abs/2010.11929
# Official paper repository: https://github.com/google-research/vision_transformer
# Implementation: https://github.com/huggingface/pytorch-image-models/blob/main/timm/models/vision_transformer.py

from functools import partial

from torch import nn
from ..layers import ACTIVATIONS, NORMS


def VisionTransformer(image_size, in_channels, num_classes, patch_size,
                      hidden_size, depth, num_heads, dropout=0.0, drop_path=0.0, qk_norm=False,
                      activation=None, norm=None):
    """Construct a timm VisionTransformer with the existing model interface."""
    from timm.models.vision_transformer import VisionTransformer as TimmViT

    if image_size < 1 or patch_size < 1 or image_size % patch_size:
        raise ValueError("ViT patch size must divide the image size")
    if not 0.0 <= drop_path < 1.0:
        raise ValueError("drop_path must be in [0, 1)")

    return TimmViT(
        img_size=image_size,
        patch_size=patch_size,
        in_chans=in_channels,
        num_classes=num_classes,
        embed_dim=hidden_size,
        depth=depth,
        num_heads=num_heads,
        mlp_ratio=4.0,
        qkv_bias=True,
        act_layer=ACTIVATIONS[activation or "gelu"],
        norm_layer=partial(NORMS[norm or "layernorm"], eps=1e-6),
        drop_rate=dropout,
        pos_drop_rate=dropout,
        proj_drop_rate=dropout,
        attn_drop_rate=dropout,
        drop_path_rate=drop_path,
        qk_norm=qk_norm,
    )


def ViT_Tiny(**kwargs):
    return VisionTransformer(hidden_size=192, depth=12, num_heads=3, **kwargs)


def ViT_S(**kwargs):
    return VisionTransformer(hidden_size=384, depth=12, num_heads=6, **kwargs)


def ViT_B(**kwargs):
    return VisionTransformer(hidden_size=768, depth=12, num_heads=12, **kwargs)


def ViT_L(**kwargs):
    return VisionTransformer(hidden_size=1024, depth=24, num_heads=16, **kwargs)


def ViT_H(**kwargs):
    return VisionTransformer(hidden_size=1280, depth=32, num_heads=16, **kwargs)


ViT_models = {
    "ViT-Tiny": ViT_Tiny, "ViT-S": ViT_S, "ViT-B": ViT_B,
    "ViT-L": ViT_L, "ViT-H": ViT_H,
}
