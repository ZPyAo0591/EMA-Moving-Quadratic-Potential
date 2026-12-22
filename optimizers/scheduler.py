import math
import torch


class TrainingSchedule(torch.optim.lr_scheduler.LambdaLR):
    def refresh_lr(self):
        """Recalculate the next update's rate after extending the epoch budget."""
        rates = [base * factor(self.last_epoch) for base, factor in zip(self.base_lrs, self.lr_lambdas, strict=True)]
        for group, rate in zip(self.optimizer.param_groups, rates, strict=True):
            group["lr"] = rate
        self._last_lr = rates


def build_schedulers(args, optimizers, steps_per_epoch):
    total_steps = args.total_epoch * steps_per_epoch
    warmup_steps = args.warmup_steps
    if args.scheduler == "cosine" and not 0 <= args.final_lr <= args.lr:
        raise ValueError("Cosine decay requires 0 <= final_lr <= lr")

    def lr_factor(step):
        if step < warmup_steps:
            return (step + 1) / warmup_steps
        if args.scheduler == "cosine":
            decay_steps = max(total_steps - warmup_steps - 1, 1)
            progress = min((step - warmup_steps) / decay_steps, 1.0)
            final_ratio = args.final_lr / args.lr if args.lr else 0.0
            return final_ratio + (1 - final_ratio) * (1 + math.cos(math.pi * progress)) / 2
        if args.scheduler == "step":
            decay_start = (warmup_steps + steps_per_epoch - 1) // steps_per_epoch
            decay_count = max(step // steps_per_epoch - decay_start, 0) // args.decay_epoch
            return args.lr_gamma ** decay_count
        return 1.0

    return [TrainingSchedule(optimizer, lr_factor) for optimizer in optimizers]
