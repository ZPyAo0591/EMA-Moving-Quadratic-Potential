# LLaMA-style causal language models, initialized from scratch.
# Paper: https://arxiv.org/abs/2302.13971
# Official Meta repository (inference): https://github.com/meta-llama/llama
# Implementation: https://github.com/huggingface/transformers/tree/main/src/transformers/models/llama
# The 124M and 350M presets are local research configurations, not Meta checkpoints.

from torch import nn
from ..layers import NORMS


class HeadNorm(nn.Module):
    """Normalize each head before the library attention applies RoPE."""
    def __init__(self, head_dim, norm=None):
        super().__init__()
        self.head_dim = head_dim
        self.norm = NORMS[norm or 'layernorm'](head_dim)

    def forward(self, x):
        return self.norm(x.reshape(*x.shape[:-1], -1, self.head_dim)).reshape_as(x)


class Llama(nn.Module):
    def __init__(self, ntoken, n_layer, n_head, n_embd, intermediate_size,
                 block_size=1024, dropout=0.0, tie_weights=True, qk_norm=False, activation=None, norm=None):
        super().__init__()
        from transformers import LlamaConfig, LlamaForCausalLM

        self.block_size = block_size
        config = LlamaConfig(
            vocab_size=ntoken,
            hidden_size=n_embd,
            intermediate_size=intermediate_size,
            num_hidden_layers=n_layer,
            num_attention_heads=n_head,
            num_key_value_heads=n_head,
            max_position_embeddings=block_size,
            hidden_act=activation or "silu",
            rms_norm_eps=1e-6,
            initializer_range=0.02,
            attention_bias=False,
            mlp_bias=False,
            attention_dropout=dropout,
            tie_word_embeddings=tie_weights,
            bos_token_id=None,
            eos_token_id=None,
            pad_token_id=None,
            use_cache=False,
        )
        self.model = LlamaForCausalLM(config)
        if norm == "layernorm":
            for layer in self.model.model.layers:
                layer.input_layernorm = nn.LayerNorm(n_embd, eps=1e-6)
                layer.post_attention_layernorm = nn.LayerNorm(n_embd, eps=1e-6)
            self.model.model.norm = nn.LayerNorm(n_embd, eps=1e-6)
        # Standard HF Llama has no QK-normalization option. Keep the native
        # attention implementation; add explicit pre-RoPE head normalization.
        if qk_norm:
            for layer in self.model.model.layers:
                attn = layer.self_attn
                attn.q_proj = nn.Sequential(attn.q_proj, HeadNorm(n_embd // n_head, norm=norm))
                attn.k_proj = nn.Sequential(attn.k_proj, HeadNorm(n_embd // n_head, norm=norm))

    def forward(self, input_ids, hidden=None):
        # Keep the same time-major interface as LSTM and GPT-2.
        if input_ids.size(0) > self.block_size:
            raise ValueError("Sequence length exceeds Llama block_size")
        output = self.model(input_ids=input_ids.transpose(0, 1).contiguous(),
                            use_cache=False, return_dict=True)
        return output.logits.transpose(0, 1).contiguous(), None


def Llama_124M(ntoken, block_size=1024, dropout=0.0, tie_weights=True, qk_norm=False, activation=None, norm=None):
    return Llama(ntoken, n_layer=12, n_head=12, n_embd=768, intermediate_size=2048,
                 block_size=block_size, dropout=dropout, tie_weights=tie_weights, qk_norm=qk_norm, activation=activation, norm=norm)


def Llama_350M(ntoken, block_size=1024, dropout=0.0, tie_weights=True, qk_norm=False, activation=None, norm=None):
    return Llama(ntoken, n_layer=24, n_head=16, n_embd=1024, intermediate_size=2688,
                 block_size=block_size, dropout=dropout, tie_weights=tie_weights, qk_norm=qk_norm, activation=activation, norm=norm)


Llama_models = {"Llama-124M": Llama_124M, "Llama-350M": Llama_350M}
