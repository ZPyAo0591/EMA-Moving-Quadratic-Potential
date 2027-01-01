# signSGD paper: https://arxiv.org/abs/1802.04434
# Author repository (MXNet): https://github.com/jxbz/signSGD
# Local PyTorch adaptation: signed gradient and optional decoupled weight decay.
# PyTorch source: https://github.com/pytorch/pytorch/blob/v2.9.1/torch/optim/sgd.py

import torch


def create_signsgd(params, lr, weight_decay=0.0, decoupled_wd=True):
    """Take the sign of the gradient, then apply the official SGD step."""
    optimizer = torch.optim.SGD(params, lr=lr, momentum=0.0)

    if weight_decay < 0:
        raise ValueError("weight_decay must be nonnegative")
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
