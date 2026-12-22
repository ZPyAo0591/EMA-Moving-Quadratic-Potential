import torch
from torch import nn


class ViTBlock(nn.Module):
    def __init__(self, hidden_size, num_heads, mlp_ratio=4):
        super().__init__()
        from timm.models.vision_transformer import Attention, Mlp

        self.norm1 = nn.LayerNorm(hidden_size, eps=1e-6)
        self.attn = Attention(hidden_size, num_heads=num_heads, qkv_bias=True)
        self.norm2 = nn.LayerNorm(hidden_size, eps=1e-6)
        self.mlp = Mlp(in_features=hidden_size, hidden_features=int(hidden_size * mlp_ratio))

    def forward(self, x):
        x = x + self.attn(self.norm1(x))
        return x + self.mlp(self.norm2(x))


class VisionTransformer(nn.Module):
    def __init__(self, image_size, in_channels, num_classes, patch_size, hidden_size, depth, num_heads):
        super().__init__()
        if patch_size < 1 or image_size % patch_size:
            raise ValueError("ViT patch size must divide the image size")

        from timm.models.vision_transformer import PatchEmbed

        self.patch_embed = PatchEmbed(img_size=image_size, patch_size=patch_size, in_chans=in_channels, embed_dim=hidden_size)
        self.cls_token = nn.Parameter(torch.zeros(1, 1, hidden_size))
        self.pos_embed = nn.Parameter(torch.zeros(1, self.patch_embed.num_patches + 1, hidden_size))
        self.blocks = nn.ModuleList(ViTBlock(hidden_size, num_heads) for _ in range(depth))
        self.norm = nn.LayerNorm(hidden_size, eps=1e-6)
        self.head = nn.Linear(hidden_size, num_classes)
        self.initialize_weights()

    def initialize_weights(self):
        nn.init.trunc_normal_(self.pos_embed, std=0.02)
        nn.init.normal_(self.cls_token, std=1e-6)

        for module in self.modules():
            if isinstance(module, nn.Linear):
                nn.init.trunc_normal_(module.weight, std=0.02)
                if module.bias is not None:
                    nn.init.zeros_(module.bias)

    def forward(self, x):
        patches = self.patch_embed(x)
        cls_token = self.cls_token.expand(x.shape[0], -1, -1)
        x = torch.cat((cls_token, patches), dim=1) + self.pos_embed

        for block in self.blocks:
            x = block(x)

        return self.head(self.norm(x[:, 0]))


#################################################################################
#                                  ViT Configs                                  #
#################################################################################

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


ViT_models = {"ViT-Tiny": ViT_Tiny, "ViT-S": ViT_S, "ViT-B": ViT_B, "ViT-L": ViT_L, "ViT-H": ViT_H}


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    model = ViT_Tiny(image_size=32, patch_size=2, in_channels=3, num_classes=10).to(device)
    x = torch.randn(2, 3, 32, 32, device=device)
    y = model(x)

    print(f"x.shape: {x.shape}, y.shape: {y.shape}")