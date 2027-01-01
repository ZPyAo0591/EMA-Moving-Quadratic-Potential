# Official PyTorch optimizers: https://github.com/pytorch/pytorch/tree/v2.9.1/torch/optim
# SGD/momentum overview: https://arxiv.org/abs/1609.04747
# Adam: https://arxiv.org/abs/1412.6980
# AdamW: https://arxiv.org/abs/1711.05101
# AdamW author repository: https://github.com/loshchil/AdamW-and-SGDW
# Lion: https://arxiv.org/abs/2302.06675
# Lion author repository: https://github.com/google/automl/tree/master/lion
# Muon: https://arxiv.org/abs/2502.16982
# Muon author repository: https://github.com/KellerJordan/Muon

import torch
from torch import nn

from .lion import Lion
from .muon import ConvMuon
from .signsgd import create_signsgd


_NO_DECAY_SUFFIXES = ("pos_embed", "cls_token", "dist_token", "gamma", "layer_scale")


def _option(args, name, default):
    value = getattr(args, name, None)
    return default if value is None else value


def _embedding_parameters(model):
    return {
        id(p) for module in model.modules() if isinstance(module, nn.Embedding)
        for p in module.parameters()
    }


def _resolve_weight_decay_policy(args):
    policy = getattr(args, "weight_decay_policy", None)
    if policy is None or policy == "auto":
        return "all" if args.optim.lower() in ("sgd", "sgdm") else "standard_no_decay"
    if policy not in ("all", "standard_no_decay"):
        raise ValueError(f"Unknown weight_decay_policy: {policy}")
    return policy


def _no_decay_parameter_ids(model):
    no_decay = _embedding_parameters(model)
    no_wd_fn = getattr(model, "no_weight_decay", None)
    declared = set(no_wd_fn()) if callable(no_wd_fn) else set()
    for name, param in model.named_parameters(remove_duplicate=False):
        if (
            param.ndim < 2
            or name in declared
            or any(name.endswith(suffix) for suffix in _NO_DECAY_SUFFIXES)
        ):
            no_decay.add(id(param))
    return no_decay


def _decay_groups(args, model, params):
    """Apply weight_decay_policy: all parameters or standard no-decay exclusions."""
    if _resolve_weight_decay_policy(args) == "all":
        return params
    no_decay_ids = _no_decay_parameter_ids(model)
    decay, no_decay = [], []
    for p in params:
        (no_decay if p.ndim < 2 or id(p) in no_decay_ids else decay).append(p)
    groups = []
    if decay:
        groups.append({"params": decay})
    if no_decay:
        groups.append({"params": no_decay, "weight_decay": 0.0})
    return groups


def split_muon_parameters(model, task=None):
    """Split trainable parameters once, including tied/shared parameters."""
    excluded = _embedding_parameters(model)
    heads = {"head", "heads", "fc", "classifier", "lm_head", "head_dist",
             "final_layer", "final"}
    if task == "language":
        heads.add("decoder")
    first_conv = next((m for m in model.modules() if isinstance(m, nn.Conv2d)), None)

    for name, module in model.named_modules():
        parts = name.split(".")
        if (module is first_conv or any(part in heads for part in parts)
                or parts[0] in ("linear", "stem", "patch_embed", "x_embedder")
                or any(part in ("patch_embed", "x_embedder") for part in parts)
                or (isinstance(module, nn.Conv2d) and module.groups != 1)):
            excluded.update(id(p) for p in module.parameters())

    eligible = set()
    for module in model.modules():
        if isinstance(module, (nn.Linear, nn.Conv2d)):
            eligible.add(id(module.weight))
        elif isinstance(module, nn.LSTM):
            eligible.update(id(p) for p in module.parameters(recurse=False) if p.ndim == 2)

    muon_params, adam_params = [], []
    for p in model.parameters():
        if not p.requires_grad:
            continue
        target = muon_params if id(p) in eligible and id(p) not in excluded and p.ndim in (2, 4) else adam_params
        target.append(p)
    return muon_params, adam_params


def create_optimizer(args, model):
    """Return a list of optimizers on disjoint original model parameters."""
    name = args.optim.lower()
    params = [p for p in model.parameters() if p.requires_grad]
    if not params:
        raise ValueError("Model has no trainable parameters")
    lr = args.lr
    wd = _option(args, "weight_decay", 0.0)
    if lr < 0 or wd < 0:
        raise ValueError("lr and weight_decay must be nonnegative")

    groups = _decay_groups(args, model, params)
    if name == "signsgd":
        if _option(args, "momentum", 0.0) != 0:
            raise ValueError("SignSGD requires momentum=0")
        return [create_signsgd(groups, lr=lr, weight_decay=wd,
                               decoupled_wd=_option(args, "decoupled_wd", True))]

    if name in ("sgd", "sgdm"):
        return [torch.optim.SGD(
            groups, lr=lr, momentum=_option(args, "momentum", 0.9),
            weight_decay=wd, nesterov=_option(args, "nesterov", False),
        )]
    if name == "lion":
        cls = getattr(torch.optim, "Lion", Lion)
        return [cls(groups, lr=lr, betas=tuple(_option(args, "betas", (0.9, 0.99))),
                    weight_decay=wd)]

    betas = tuple(_option(args, "betas", (0.9, 0.999)))
    if name in ("adam", "adamw"):
        cls = torch.optim.Adam if name == "adam" else torch.optim.AdamW
        return [cls(groups, lr=lr, betas=betas,
                    eps=_option(args, "eps", 1e-8), weight_decay=wd)]

    if name != "muon":
        raise ValueError(f"Unknown optimizer: {args.optim}")
    if not hasattr(torch.optim, "Muon"):
        raise RuntimeError("Muon requires PyTorch 2.9 or newer")

    muon_params, adam_params = split_muon_parameters(model, getattr(args, "task", None))
    if not muon_params:
        raise ValueError("Model has no eligible hidden weights for Muon")
    cls = ConvMuon if any(p.ndim == 4 for p in muon_params) else torch.optim.Muon
    optimizers = [cls(
        _decay_groups(args, model, muon_params), lr=lr, weight_decay=wd,
        momentum=_option(args, "momentum", 0.95),
        nesterov=_option(args, "nesterov", True),
        ns_coefficients=tuple(_option(args, "ns_coefficients", (3.4445, -4.775, 2.0315))),
        eps=_option(args, "muon_eps", _option(args, "eps", 1e-7)),
        ns_steps=_option(args, "ns_steps", 5),
        adjust_lr_fn=_option(args, "muon_adjust_lr_fn", "match_rms_adamw"),
    )]
    if adam_params:
        optimizers.append(torch.optim.AdamW(
            _decay_groups(args, model, adam_params), lr=lr, betas=betas,
            eps=_option(args, "adam_eps", 1e-8), weight_decay=wd,
        ))
    return optimizers
