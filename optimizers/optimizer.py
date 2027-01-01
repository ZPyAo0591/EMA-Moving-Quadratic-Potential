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


class _XLABaseOptimizer(torch.optim.Optimizer):
    """Hold 0-D device LR tensors to avoid per-step XLA graph recompilation."""

    def _init_lr_tensors(self):
        self._lr_tensors = [
            torch.tensor(float(group["lr"]), device="cpu", dtype=torch.float32).to(group["params"][0].device)
            if group["params"] else None
            for group in self.param_groups
        ]

    def sync_lr(self):
        if len(getattr(self, "_lr_tensors", ())) != len(self.param_groups):
            self._init_lr_tensors()
            return
        for group, lr_tensor in zip(self.param_groups, self._lr_tensors, strict=True):
            if lr_tensor is not None:
                lr_tensor.copy_(
                    torch.tensor(float(group["lr"]), device="cpu", dtype=torch.float32).to(lr_tensor.device)
                )


class _XLASGD(_XLABaseOptimizer):
    """XLA-safe SGD with pre-allocated momentum buffers and tensor LR."""

    def __init__(self, params, lr=1e-3, momentum=0.0, weight_decay=0.0, nesterov=False):
        if lr < 0.0:
            raise ValueError(f"Invalid learning rate: {lr}")
        if momentum < 0.0:
            raise ValueError(f"Invalid momentum value: {momentum}")
        if weight_decay < 0.0:
            raise ValueError(f"Invalid weight_decay value: {weight_decay}")
        if nesterov and momentum <= 0.0:
            raise ValueError("Nesterov momentum requires a momentum")
        defaults = dict(lr=float(lr), momentum=float(momentum),
                        weight_decay=float(weight_decay), nesterov=bool(nesterov))
        super().__init__(params, defaults)
        self._init_lr_tensors()
        self._init_state()

    def _init_state(self):
        for group in self.param_groups:
            if group["momentum"] != 0.0:
                for p in group["params"]:
                    state = self.state[p]
                    if "momentum_buffer" not in state:
                        state["momentum_buffer"] = torch.zeros_like(p)

    def load_state_dict(self, state_dict):
        super().load_state_dict(state_dict)
        self._init_state()
        self.sync_lr()

    @torch.no_grad()
    def step(self, closure=None):
        loss = None
        if closure is not None:
            with torch.enable_grad():
                loss = closure()
        for group, lr_t in zip(self.param_groups, self._lr_tensors, strict=True):
            momentum = group["momentum"]
            wd = group["weight_decay"]
            nesterov = group["nesterov"]
            for p in group["params"]:
                if p.grad is None:
                    continue
                grad = p.grad
                if wd != 0.0:
                    grad = grad.add(p, alpha=wd)
                if momentum != 0.0:
                    buf = self.state[p]["momentum_buffer"]
                    buf.mul_(momentum).add_(grad)
                    grad = grad.add(buf, alpha=momentum) if nesterov else buf
                p.addcmul_(grad, lr_t.to(p.dtype), value=-1.0)
        return loss


class _XLAAdam(_XLABaseOptimizer):
    """XLA-safe Adam/AdamW with pre-allocated state and tensor LR/step ops."""

    def __init__(self, params, lr=1e-3, betas=(0.9, 0.999), eps=1e-8,
                 weight_decay=0.0, *, decoupled_wd=False):
        if lr < 0.0:
            raise ValueError(f"Invalid learning rate: {lr}")
        if eps < 0.0:
            raise ValueError(f"Invalid epsilon value: {eps}")
        if not 0.0 <= betas[0] < 1.0 or not 0.0 <= betas[1] < 1.0:
            raise ValueError(f"Invalid betas: {betas}")
        if weight_decay < 0.0:
            raise ValueError(f"Invalid weight_decay value: {weight_decay}")
        defaults = dict(lr=float(lr), betas=(float(betas[0]), float(betas[1])),
                        eps=float(eps), weight_decay=float(weight_decay),
                        decoupled_wd=bool(decoupled_wd))
        super().__init__(params, defaults)
        self._init_lr_tensors()
        self._init_state()

    def _init_state(self):
        for group in self.param_groups:
            for p in group["params"]:
                state = self.state[p]
                if "step" not in state:
                    state["step"] = torch.zeros((), device=p.device, dtype=torch.float32)
                else:
                    state["step"] = state["step"].to(device=p.device, dtype=torch.float32)
                if "exp_avg" not in state:
                    state["exp_avg"] = torch.zeros_like(p)
                if "exp_avg_sq" not in state:
                    state["exp_avg_sq"] = torch.zeros_like(p)

    def load_state_dict(self, state_dict):
        super().load_state_dict(state_dict)
        self._init_state()
        self.sync_lr()

    @torch.no_grad()
    def step(self, closure=None):
        loss = None
        if closure is not None:
            with torch.enable_grad():
                loss = closure()
        for group, lr_t in zip(self.param_groups, self._lr_tensors, strict=True):
            beta1, beta2 = group["betas"]
            eps = group["eps"]
            wd = group["weight_decay"]
            decoupled = group["decoupled_wd"]
            for p in group["params"]:
                if p.grad is None:
                    continue
                grad = p.grad
                state = self.state[p]
                exp_avg = state["exp_avg"]
                exp_avg_sq = state["exp_avg_sq"]
                step_t = state["step"]
                step_t.add_(1.0)

                if wd != 0.0:
                    if decoupled:
                        p.addcmul_(p, lr_t.to(p.dtype), value=-wd)
                    else:
                        grad = grad.add(p, alpha=wd)

                exp_avg.lerp_(grad, 1.0 - beta1)
                exp_avg_sq.mul_(beta2).addcmul_(grad, grad, value=1.0 - beta2)

                bias_correction1 = 1.0 - beta1 ** step_t
                bias_correction2 = 1.0 - beta2 ** step_t
                step_size = (lr_t / bias_correction1).to(p.dtype)
                denom = (exp_avg_sq.sqrt() / bias_correction2.sqrt().to(p.dtype)).add_(eps)
                p.addcmul_(exp_avg / denom, step_size, value=-1.0)
        return loss


def create_optimizer(args, model):
    """Return a list of optimizers on disjoint original model parameters."""
    name = args.optim.lower()
    params = [p for p in model.parameters() if p.requires_grad]
    if not params:
        raise ValueError("Model has no trainable parameters")
    is_xla = params[0].device.type == "xla"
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
        cls = _XLASGD if is_xla else torch.optim.SGD
        return [cls(
            groups, lr=lr, momentum=_option(args, "momentum", 0.9),
            weight_decay=wd, nesterov=_option(args, "nesterov", False),
        )]
    if name == "lion":
        cls = getattr(torch.optim, "Lion", Lion)
        return [cls(groups, lr=lr, betas=tuple(_option(args, "betas", (0.9, 0.99))),
                    weight_decay=wd)]

    betas = tuple(_option(args, "betas", (0.9, 0.999)))
    if name in ("adam", "adamw"):
        if is_xla:
            return [_XLAAdam(
                groups, lr=lr, betas=betas,
                eps=_option(args, "eps", 1e-8), weight_decay=wd,
                decoupled_wd=(name == "adamw"),
            )]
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
        adam_groups = _decay_groups(args, model, adam_params)
        if is_xla:
            optimizers.append(_XLAAdam(
                adam_groups, lr=lr, betas=betas,
                eps=_option(args, "adam_eps", 1e-8), weight_decay=wd,
                decoupled_wd=True,
            ))
        else:
            optimizers.append(torch.optim.AdamW(
                adam_groups, lr=lr, betas=betas,
                eps=_option(args, "adam_eps", 1e-8), weight_decay=wd,
            ))
    return optimizers
