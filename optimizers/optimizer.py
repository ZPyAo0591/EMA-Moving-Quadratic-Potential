import torch
from torch import nn
from .signsgd import create_signsgd


def create_optimizer(args, model):
    """Return one or two official torch optimizers on disjoint parameter sets."""
    if args.optim == "sgd":
        return [torch.optim.SGD(
            model.parameters(), lr=args.lr, momentum=args.momentum, weight_decay=args.weight_decay
        )]
    if args.optim == "signsgd":
        if args.momentum != 0:
            raise ValueError("SignSGD requires --momentum 0")
        return [create_signsgd(model.parameters(), lr=args.lr, weight_decay=args.weight_decay)]

    adam_options = dict(betas=tuple(args.betas), eps=args.eps, weight_decay=args.weight_decay)
    if args.optim in ("adam", "adamw"):
        optimizer_class = torch.optim.Adam if args.optim == "adam" else torch.optim.AdamW
        return [optimizer_class(model.parameters(), lr=args.lr, **adam_options)]

    if args.optim != "muon":
        raise ValueError(f"Unknown optimizer: {args.optim}")
    if not hasattr(torch.optim, "Muon"):
        raise ValueError("--optim muon requires PyTorch 2.9 or newer")
    # A hidden matrix uses Muon. Keep embeddings, heads and non-matrices on AdamW.
    adam_modules = (nn.Embedding,)
    head_modules = ("head", "linear", "classifier", "decoder", "final_layer")
    excluded = {
        id(parameter)
        for name, module in model.named_modules()
        if isinstance(module, adam_modules) or name.split(".")[0] in head_modules
        for parameter in module.parameters()
    }
    muon_params = []
    adam_params = []
    for parameter in model.parameters():
        if parameter.ndim == 2 and id(parameter) not in excluded:
            muon_params.append(parameter)
        else:
            adam_params.append(parameter)
    if not muon_params:
        raise ValueError("This model has no eligible hidden matrices for torch.optim.Muon")
    optimizers = [torch.optim.Muon(
        muon_params, lr=args.lr, momentum=args.momentum, weight_decay=args.weight_decay,
        adjust_lr_fn="match_rms_adamw",
    )]
    if adam_params:
        optimizers.append(torch.optim.AdamW(adam_params, lr=args.adamw_lr, **adam_options))
    return optimizers
