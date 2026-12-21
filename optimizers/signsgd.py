import torch


def create_signsgd(params, lr, weight_decay=0.0):
    """Take the sign of the gradient, then apply the official SGD step."""
    optimizer = torch.optim.SGD(params, lr=lr, momentum=0.0)

    @torch.no_grad()
    def sign_gradients(optimizer, _args, _kwargs):
        for group in optimizer.param_groups:
            for parameter in group["params"]:
                gradient = parameter.grad
                if gradient is None:
                    continue
                if weight_decay:
                    gradient.add_(parameter, alpha=weight_decay)
                gradient.sign_()

    optimizer.register_step_pre_hook(sign_gradients)
    return optimizer
