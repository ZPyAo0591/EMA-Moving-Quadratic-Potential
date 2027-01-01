from torch import nn


ACTIVATIONS = {
    "relu": nn.ReLU,
    "gelu": nn.GELU,
    "silu": nn.SiLU,
    "softplus": nn.Softplus,
    "tanh": nn.Tanh,
}

NORMS = {
    "layernorm": nn.LayerNorm,
    "rmsnorm": nn.RMSNorm,
}


def replace_activation(model, activation):
    """Replace explicit activation modules in a library model, if requested."""
    if activation is not None:
        for name, child in model.named_children():
            if isinstance(child, tuple(ACTIVATIONS.values())):
                setattr(model, name, ACTIVATIONS[activation]())
            else:
                replace_activation(child, activation)
    return model
