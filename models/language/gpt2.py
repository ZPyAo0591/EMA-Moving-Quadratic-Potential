# GPT-2 for language modeling; local PyTorch implementation with nanoGPT-style blocks.
# Original report: https://cdn.openai.com/better-language-models/language_models_are_unsupervised_multitask_learners.pdf
# Official OpenAI repository (TensorFlow): https://github.com/openai/gpt-2
# PyTorch reference and OpenWebText recipe: https://github.com/karpathy/nanoGPT
# The local implementation retains nn.Linear projections and the [T, B] interface.

import math

import torch
from torch import nn
from torch.nn import functional as F
from ..layers import ACTIVATIONS, NORMS


class CausalSelfAttention(nn.Module):
    def __init__(self, n_embd, n_head, dropout=0.1, qk_norm=False, norm=None):
        super().__init__()
        if n_embd % n_head != 0:
            raise ValueError("n_embd must be divisible by n_head")
        self.n_head = n_head
        self.head_dim = n_embd // n_head
        self.dropout = dropout

        self.c_attn = nn.Linear(n_embd, 3 * n_embd)
        self.c_proj = nn.Linear(n_embd, n_embd)
        self.resid_drop = nn.Dropout(dropout)
        self.q_norm = NORMS[norm or 'layernorm'](self.head_dim) if qk_norm else nn.Identity()
        self.k_norm = NORMS[norm or 'layernorm'](self.head_dim) if qk_norm else nn.Identity()

    def forward(self, x):
        batch_size, seq_len, channels = x.shape
        q, k, v = self.c_attn(x).split(channels, dim=-1)
        q = q.view(batch_size, seq_len, self.n_head, self.head_dim).transpose(1, 2)
        k = k.view(batch_size, seq_len, self.n_head, self.head_dim).transpose(1, 2)
        v = v.view(batch_size, seq_len, self.n_head, self.head_dim).transpose(1, 2)

        y = F.scaled_dot_product_attention(
            self.q_norm(q), self.k_norm(k), v,
            dropout_p=self.dropout if self.training else 0.0,
            is_causal=True,
        )
        y = y.transpose(1, 2).contiguous().view(batch_size, seq_len, channels)
        return self.resid_drop(self.c_proj(y))


class GPT2Block(nn.Module):
    def __init__(self, n_embd, n_head, dropout=0.1, qk_norm=False, activation=None, norm=None):
        super().__init__()
        self.ln1 = NORMS[norm or 'layernorm'](n_embd)
        self.attn = CausalSelfAttention(n_embd, n_head, dropout=dropout, qk_norm=qk_norm, norm=norm)
        self.ln2 = NORMS[norm or 'layernorm'](n_embd)
        self.mlp = nn.Sequential(
            nn.Linear(n_embd, 4 * n_embd),
            ACTIVATIONS[activation or 'gelu'](),
            nn.Linear(4 * n_embd, n_embd),
            nn.Dropout(dropout),
        )

    def forward(self, x):
        x = x + self.attn(self.ln1(x))
        x = x + self.mlp(self.ln2(x))
        return x


class GPT2(nn.Module):
    def __init__(self, ntoken, n_layer, n_head, n_embd, block_size=1024, dropout=0.1, tie_weights=False, qk_norm=False, activation=None, norm=None):
        super().__init__()
        self.block_size = block_size
        self.n_layer = n_layer

        self.token_emb = nn.Embedding(ntoken, n_embd)
        self.pos_emb = nn.Embedding(block_size, n_embd)
        self.drop = nn.Dropout(dropout)
        self.blocks = nn.ModuleList([GPT2Block(n_embd, n_head, dropout=dropout, qk_norm=qk_norm, activation=activation, norm=norm) for _ in range(n_layer)])
        self.ln_f = NORMS[norm or 'layernorm'](n_embd)
        self.head = nn.Linear(n_embd, ntoken, bias=False)

        self.apply(self._init_weights)
        for name, param in self.named_parameters():
            if name.endswith("c_proj.weight") or name.endswith("mlp.2.weight"):
                nn.init.normal_(param, mean=0.0, std=0.02 / math.sqrt(2 * n_layer))

        if tie_weights:
            self.head.weight = self.token_emb.weight

    def _init_weights(self, module):
        if isinstance(module, nn.Linear):
            nn.init.normal_(module.weight, mean=0.0, std=0.02)
            if module.bias is not None:
                nn.init.zeros_(module.bias)
        elif isinstance(module, nn.Embedding):
            nn.init.normal_(module.weight, mean=0.0, std=0.02)

    def forward(self, input_ids, hidden=None):
        # Accept [T, B] to match TextBatches and LSTM's forward interface.
        x = input_ids.t()
        _, seq_len = x.shape
        if seq_len > self.block_size:
            raise ValueError(f"Sequence length {seq_len} exceeds GPT2 block_size {self.block_size}")

        pos = torch.arange(seq_len, device=x.device)
        x = self.drop(self.token_emb(x) + self.pos_emb(pos))
        for block in self.blocks:
            x = block(x)
        logits = self.head(self.ln_f(x))

        return logits.transpose(0, 1).contiguous(), None


#################################################################################
#                                 GPT-2 Configs                                 #
#################################################################################

def GPT2_Tiny(ntoken, block_size=1024, dropout=0.1, **kwargs):
    return GPT2(ntoken, n_layer=4, n_head=4, n_embd=256, block_size=block_size, dropout=dropout, **kwargs)


def GPT2_Mini(ntoken, block_size=1024, dropout=0.1, **kwargs):
    return GPT2(ntoken, n_layer=6, n_head=6, n_embd=384, block_size=block_size, dropout=dropout, **kwargs)


def GPT2_Small(ntoken, block_size=1024, dropout=0.1, **kwargs):
    return GPT2(ntoken, n_layer=12, n_head=12, n_embd=768, block_size=block_size, dropout=dropout, **kwargs)


def GPT2_Medium(ntoken, block_size=1024, dropout=0.1, **kwargs):
    return GPT2(ntoken, n_layer=24, n_head=16, n_embd=1024, block_size=block_size, dropout=dropout, **kwargs)


def GPT2_Large(ntoken, block_size=1024, dropout=0.1, **kwargs):
    return GPT2(ntoken, n_layer=36, n_head=20, n_embd=1280, block_size=block_size, dropout=dropout, **kwargs)


def GPT2_XL(ntoken, block_size=1024, dropout=0.1, **kwargs):
    return GPT2(ntoken, n_layer=48, n_head=25, n_embd=1600, block_size=block_size, dropout=dropout, **kwargs)


GPT2_models = {
    "GPT2-Tiny": GPT2_Tiny,
    "GPT2-Mini": GPT2_Mini,
    "GPT2-Small": GPT2_Small,
    "GPT2-Medium": GPT2_Medium,
    "GPT2-Large": GPT2_Large,
    "GPT2-XL": GPT2_XL,
}


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    model = GPT2_Tiny(ntoken=10000).to(device)
    x = torch.randint(0, 10000, (35, 20), device=device)
    y, hidden = model(x)

    print(f"x.shape: {x.shape}, y.shape: {y.shape}, hidden: {hidden}")
