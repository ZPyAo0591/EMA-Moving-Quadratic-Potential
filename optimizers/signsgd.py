# signSGD paper: https://arxiv.org/abs/1802.04434
# Author repository (MXNet): https://github.com/jxbz/signSGD
# Local PyTorch adaptation: signed gradient and optional decoupled weight decay.
# PyTorch source: https://github.com/pytorch/pytorch/blob/v2.9.1/torch/optim/sgd.py

import torch


def create_signsgd(params, lr, weight_decay=0.0, decoupled_wd=True):
    """Take the sign of the gradient, then apply the official SGD step."""
    if weight_decay < 0:
        raise ValueError("weight_decay must be nonnegative")
    if isinstance(params, list) and params and isinstance(params[0], dict):
        sgd_groups = []
        group_wds = []
        for group in params:
            group_wd = group.get("weight_decay", weight_decay)
            if group_wd < 0:
                raise ValueError("weight_decay must be nonnegative")
            sgd_groups.append({**group, "weight_decay": 0.0})
            group_wds.append(group_wd)
        optimizer = torch.optim.SGD(sgd_groups, lr=lr, momentum=0.0)
        for group, group_wd in zip(optimizer.param_groups, group_wds, strict=True):
            group.update(sign_weight_decay=group_wd, decoupled_wd=decoupled_wd)
    else:
        optimizer = torch.optim.SGD(params, lr=lr, momentum=0.0)
        for group in optimizer.param_groups:
            group.update(sign_weight_decay=weight_decay, decoupled_wd=decoupled_wd)

    @torch.no_grad()
    def sign_gradients(optimizer, _args, _kwargs):
        for group in optimizer.param_groups:
            for parameter in group["params"]:
                gradient = parameter.grad
                if gradient is None:
                    continue
                wd = group["sign_weight_decay"]
                if group["decoupled_wd"]:
                    parameter.mul_(1 - group["lr"] * wd)
                elif wd:
                    gradient.add_(parameter, alpha=wd)
                gradient.sign_()

    optimizer.register_step_pre_hook(sign_gradients)
    return optimizer
