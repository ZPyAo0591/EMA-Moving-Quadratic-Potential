import math
import torch


def build_schedulers(args, optimizers, steps_per_epoch):
    total_steps = args.total_epoch * steps_per_epoch
    warmup_steps = args.warmup_steps

    def lr_factor(step):
        if step < warmup_steps:
            return (step + 1) / warmup_steps
        if args.scheduler == "cosine":
            decay_steps = max(total_steps - warmup_steps - 1, 1)
            progress = min((step - warmup_steps) / decay_steps, 1.0)
            return args.min_lr_ratio + (1 - args.min_lr_ratio) * (1 + math.cos(math.pi * progress)) / 2
        if args.scheduler == "step":
            decay_start = (warmup_steps + steps_per_epoch - 1) // steps_per_epoch
            decay_count = max(step // steps_per_epoch - decay_start, 0) // args.decay_epoch
            return args.lr_gamma ** decay_count
        return 1.0

    return [torch.optim.lr_scheduler.LambdaLR(optimizer, lr_factor) for optimizer in optimizers]
