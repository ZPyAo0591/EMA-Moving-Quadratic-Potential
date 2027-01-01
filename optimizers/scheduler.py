# PyTorch scheduler source: https://github.com/pytorch/pytorch/blob/v2.9.1/torch/optim/lr_scheduler.py
# Cosine schedule (SGDR): https://arxiv.org/abs/1608.03983
# SGDR repository: https://github.com/loshchil/SGDR
# Warmup-Stable-Decay (MiniCPM): https://arxiv.org/abs/2404.06395
# MiniCPM repository: https://github.com/OpenBMB/MiniCPM

import math
import torch


class TrainingSchedule(torch.optim.lr_scheduler.LambdaLR):
    def refresh_lr(self):
        """Recalculate the next update's rate using the current schedule."""
        rates = [base * factor(self.last_epoch) for base, factor in zip(self.base_lrs, self.lr_lambdas, strict=True)]
        for group, rate in zip(self.optimizer.param_groups, rates, strict=True):
            group["lr"] = rate
        self._last_lr = rates


def build_schedulers(args, optimizers, steps_per_epoch):
    """All durations and LR updates are in optimizer steps."""
    if steps_per_epoch < 1:
        raise ValueError("steps_per_epoch must be positive")
    name = args.scheduler.lower()
    if name not in ("constant", "cosine", "step", "multistep", "wsd"):
        raise ValueError(f"Unknown scheduler: {args.scheduler}")

    total_steps = getattr(args, "total_steps", None)
    if total_steps is None:
        total_tokens = getattr(args, "total_tokens", None)
        if total_tokens is not None:
            tokens_per_step = args.global_batch_size * args.bptt
            if tokens_per_step < 1 or total_tokens < 1:
                raise ValueError("Invalid token budget")
            total_steps = math.ceil(total_tokens / tokens_per_step)
        else:
            total_steps = args.total_epoch * steps_per_epoch
    if total_steps < 1:
        raise ValueError("total_steps must be positive")

    warmup_steps = getattr(args, "warmup_steps", None)
    if warmup_steps is None:
        warmup_epochs = getattr(args, "warmup_epochs", None)
        warmup_steps = (int(warmup_epochs * steps_per_epoch) if warmup_epochs is not None
                        else int(total_steps * (getattr(args, "warmup_fraction", None) or 0.0)))
    if not 0 <= warmup_steps <= total_steps:
        raise ValueError("warmup_steps must be in [0, total_steps]")

    final_ratio = getattr(args, "final_lr_ratio", None)
    if final_ratio is None:
        final_ratio = (getattr(args, "final_lr", None) or 0.0) / args.lr if args.lr else 0.0
    if name in ("cosine", "wsd") and not 0 <= final_ratio <= 1:
        raise ValueError("final LR must be between zero and peak LR")

    gamma = getattr(args, "lr_gamma", 0.1)
    if name in ("step", "multistep") and not 0 < gamma <= 1:
        raise ValueError("lr_gamma must be in (0, 1]")
    if name == "step" and args.decay_epoch < 1:
        raise ValueError("decay_epoch must be positive")

    milestones = ()
    if name == "multistep":
        epochs = getattr(args, "milestones", None)
        if epochs is None:
            fractions = getattr(args, "milestone_fractions", None) or (0.5, 0.75)
            epochs = [round(args.total_epoch * f) for f in fractions]
        milestones = tuple(sorted(int(epoch * steps_per_epoch) for epoch in epochs))
        if not milestones or any(not warmup_steps <= m < total_steps for m in milestones):
            raise ValueError("MultiStep milestones must follow warmup and precede the end")

    if name == "wsd":
        decay_fraction = getattr(args, "decay_fraction", 0.2)
        stable_fraction = getattr(args, "stable_fraction", None)
        if not 0 < decay_fraction <= 1:
            raise ValueError("WSD decay_fraction must be in (0, 1]")
        if stable_fraction is not None and (
            not 0 <= stable_fraction <= 1
            or abs(warmup_steps / total_steps + stable_fraction + decay_fraction - 1) > 1 / total_steps + 1e-12
        ):
            raise ValueError("WSD warmup, stable and decay phases must sum to one")
        decay_steps = max(int(total_steps * decay_fraction), 1)
        decay_start = total_steps - decay_steps
        if decay_start < warmup_steps:
            raise ValueError("WSD decay overlaps warmup")
        decay_shape = getattr(args, "decay_shape", "linear")
        if decay_shape not in ("linear", "cosine"):
            raise ValueError("Unknown WSD decay shape")

    def lr_factor(step):
        if step < warmup_steps:
            return (step + 1) / warmup_steps
        if name == "cosine":
            length = total_steps - warmup_steps
            progress = 1.0 if length <= 1 else min((step - warmup_steps) / (length - 1), 1.0)
            return final_ratio + (1 - final_ratio) * (1 + math.cos(math.pi * progress)) / 2
        if name == "step":
            decay_start_epoch = (warmup_steps + steps_per_epoch - 1) // steps_per_epoch
            decay_count = max(step // steps_per_epoch - decay_start_epoch, 0) // args.decay_epoch
            return gamma ** decay_count
        if name == "multistep":
            return gamma ** sum(step >= m for m in milestones)
        if name == "wsd" and step >= decay_start:
            progress = 1.0 if decay_steps == 1 else min((step - decay_start) / (decay_steps - 1), 1.0)
            remaining = 1 - progress if decay_shape == "linear" else (1 + math.cos(math.pi * progress)) / 2
            return final_ratio + (1 - final_ratio) * remaining
        return 1.0

    return [TrainingSchedule(optimizer, lr_factor) for optimizer in optimizers]
