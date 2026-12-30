# Muon: PyTorch's official update, with a convolution-to-matrix adapter.
# Original implementation: https://github.com/KellerJordan/Muon
# Original write-up: https://kellerjordan.github.io/posts/muon/
# RMS-matched Muon paper: https://arxiv.org/abs/2502.16982
# RMS-matched implementation: https://github.com/MoonshotAI/Moonlight
# PyTorch 2.9.1 source: https://github.com/pytorch/pytorch/blob/v2.9.1/torch/optim/_muon.py

import torch


class ConvMuon(torch.optim.Optimizer):
    """Apply official Muon to 2D weights and flattened Conv2d weights.

    Optimizer groups retain the original model parameters, not shadow
    Parameters. Only the update receives flattened tensors.
    """

    def __init__(self, params, lr=1e-3, weight_decay=0.1, momentum=0.95,
                 nesterov=True, ns_coefficients=(3.4445, -4.775, 2.0315),
                 eps=1e-7, ns_steps=5, adjust_lr_fn="match_rms_adamw"):
        if lr < 0 or weight_decay < 0 or not 0 <= momentum < 1:
            raise ValueError("Invalid Muon lr, weight_decay or momentum")
        if eps <= 0 or not 1 <= ns_steps < 100 or len(ns_coefficients) != 3:
            raise ValueError("Invalid Newton-Schulz configuration")
        if adjust_lr_fn not in (None, "original", "match_rms_adamw"):
            raise ValueError("Unknown Muon learning-rate adjustment")
        defaults = dict(lr=lr, weight_decay=weight_decay, momentum=momentum,
                        nesterov=nesterov, ns_coefficients=tuple(ns_coefficients),
                        eps=eps, ns_steps=ns_steps, adjust_lr_fn=adjust_lr_fn)
        super().__init__(params, defaults)
        for group in self.param_groups:
            if any(p.ndim not in (2, 4) for p in group["params"]):
                raise ValueError("ConvMuon expects matrix or Conv2d weights")

    @torch.no_grad()
    def step(self, closure=None):
        # In the repository's pinned torch 2.9.1 this is an internal API.
        # Newer versions may expose it publicly.
        try:
            from torch.optim.functional import muon
        except ImportError:
            from torch.optim._muon import muon

        loss = None
        if closure is not None:
            with torch.enable_grad():
                loss = closure()

        for group in self.param_groups:
            options = {key: group[key] for key in (
                "lr", "weight_decay", "momentum", "nesterov",
                "ns_coefficients", "eps", "ns_steps", "adjust_lr_fn",
            )}
            for p in group["params"]:
                if p.grad is None:
                    continue
                if p.is_complex() or p.grad.layout != torch.strided:
                    raise RuntimeError("Muon requires dense real gradients")

                # reshape can copy channels-last weights. Copy back after
                # the update in that case; never change p.shape or p.grad.
                weight = p.reshape(p.shape[0], -1)
                grad = p.grad.reshape_as(weight)
                state = self.state[p]
                if "momentum_buffer" not in state:
                    state["momentum_buffer"] = torch.zeros_like(grad)
                buffer = state["momentum_buffer"]

                muon([weight], [grad], [buffer], has_complex=False, **options)
                if weight.data_ptr() != p.data_ptr():
                    p.copy_(weight.reshape_as(p))
        return loss
