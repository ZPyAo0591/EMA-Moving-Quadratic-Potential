from contextlib import nullcontext
from copy import deepcopy
from pathlib import Path
import numpy as np
from itertools import islice

import torch
from . import dist_util


class Trainer:
    def __init__(
        self, args, device, model, ema_models, optimizer,
        train_loader, pbar=None, *, criterion, hooks=None,
    ):
        self.args = args
        self.device = device
        self.model = model
        self.ema_models = ema_models
        self.optimizers = [optimizer] if isinstance(optimizer, torch.optim.Optimizer) else optimizer
        self.parameters = [
            parameter for item in self.optimizers for group in item.param_groups for parameter in group["params"]
        ]
        self.train_loader = train_loader
        self.pbar = pbar
        self.criterion = criterion
        self.hooks = hooks
        self.step = 0
        self.epoch = 0
        self.last_lr = None
        self.mix = None
        if args.task == "classification":
            from torchvision.transforms.v2 import MixUp, CutMix, RandomChoice
            transforms = []
            if getattr(args, "mixup_alpha", 0):
                transforms.append(MixUp(alpha=args.mixup_alpha, num_classes=args.num_classes))
            if getattr(args, "cutmix_alpha", 0):
                transforms.append(CutMix(alpha=args.cutmix_alpha, num_classes=args.num_classes))
            self.mix = RandomChoice(transforms) if len(transforms)>1 else transforms[0] if transforms else None

        self.grad_accumulation = args.grad_accumulation
        self.datalooper = None
        self.hidden = None
        self.did_step = False
        self.last_count = 0
        self.last_metric_sum = 0.0
        scaler_device = "cuda" if device.type == "cuda" else "cpu"
        self.scaler = torch.amp.GradScaler(
            scaler_device, enabled=bool(args.amp and args.precision == torch.float16 and device.type == "cuda")
        )

    def __len__(self):
        return (len(self.train_loader) + self.grad_accumulation - 1) // self.grad_accumulation

    def set_epoch(self, epoch=None, skip_batches=0, hidden=None):
        self.epoch = self.epoch + 1 if epoch is None else epoch
        self.datalooper = iter(self.train_loader)
        self.hidden = hidden
        for _ in range(skip_batches):
            next(self.datalooper)

    def _compute_loss(self, inputs, targets):
        if self.mix is not None and torch.rand(()).item() < getattr(self.args, "mixup_prob", 1.):
            inputs, targets = self.mix(inputs, targets.to(inputs.device))
        output, target, hidden = self.criterion.get_output_and_target(
            self.model, inputs, targets, self.hidden
        )
        self.hidden = tuple(state.detach() for state in hidden) if hidden is not None else None
        loss = self.criterion(output, target)
        with torch.no_grad():
            if self.criterion.task == "classification":
                labels = output.argmax(dim=1)
                self.metric_sum += (target.gather(1, labels[:, None]).sum() if target.ndim == 2
                                    else labels.eq(target).sum())
            elif self.criterion.task == "language":
                if self.args.loss == "cross_entropy" and self.args.label_smoothing == 0:
                    self.metric_sum += loss.detach().float() * target.numel()
                else:
                    self.metric_sum += torch.nn.functional.cross_entropy(output.detach().float(), target, reduction="sum")
        return loss

    def _step_optimizers(self):
        multiple_with_scaling = len(self.optimizers) > 1 and self.scaler.is_enabled()
        if self.args.grad_clip is not None or multiple_with_scaling:
            for optimizer in self.optimizers:
                self.scaler.unscale_(optimizer)
        if multiple_with_scaling:
            # GradScaler skips each optimizer independently. Skip both on overflow.
            finite = torch.stack([
                parameter.grad.isfinite().all() for parameter in self.parameters if parameter.grad is not None
            ]).all()
            if not finite.item():
                self.scaler.update()
                return False
        if self.args.grad_clip is not None:
            torch.nn.utils.clip_grad_norm_(self.parameters, self.args.grad_clip)
        previous_scale = self.scaler.get_scale()
        for optimizer in self.optimizers:
            self.scaler.step(optimizer)
        self.scaler.update()
        return self.scaler.get_scale() >= previous_scale

    def train_step(self, step, sync_metrics=True):
        self.did_step = False
        remaining = len(self.train_loader) - step * self.grad_accumulation
        num_batches = min(self.grad_accumulation, remaining)
        batches = list(islice(self.datalooper, num_batches)) if num_batches > 0 else []
        if not batches:
            raise StopIteration

        counts = [
            targets.numel() if self.criterion.task == "language" else inputs.size(0)
            for inputs, targets in batches
        ]
        self.last_count = sum(counts)
        self.model.train()
        self.model.zero_grad(set_to_none=True)
        total_loss = torch.zeros((), device=self.device, dtype=torch.float32)
        self.metric_sum = torch.zeros_like(total_loss)

        for batch_idx, ((inputs, targets), count) in enumerate(zip(batches, counts, strict=True)):
            sync_context = (
                self.model.no_sync() if self.args.parallel and batch_idx < len(batches) - 1
                else nullcontext()
            )
            with sync_context:
                with dist_util.autocast(self.device, dtype=self.args.precision, enabled=self.args.amp):
                    inputs = inputs.to(self.device, non_blocking=self.device.type == "cuda")
                    loss = self._compute_loss(inputs, targets) * (count / self.last_count)
                self.scaler.scale(loss).backward()
            total_loss += loss.detach().float()

        rates = {float(group["lr"]) for opt in self.optimizers for group in opt.param_groups}
        if len(rates) != 1:
            raise ValueError("Algorithm 1 requires one shared base learning rate")
        self.last_lr = rates.pop()
        if self.hooks:
            self.hooks.before(self.step, self.epoch)
        self.did_step = self._step_optimizers()
        if self.did_step:
            self.step += 1
            if self.hooks:
                self.hooks.after_optimizer(self.step, self.epoch)
            betas = {ema.name: ema.update(self.model, self.last_lr) for ema in self.ema_models}
            if self.hooks:
                self.hooks.after_ema(self.step, self.epoch, betas, self.last_lr, self.last_count * getattr(self.args, "world_size", 1), step+1)
        elif self.hooks:
            self.hooks.skipped(self.step, self.epoch)

        dist_util.mark_step(self.device)
        if not sync_metrics:
            self.last_metric_sum = 0.0
            if self.pbar is not None:
                self.pbar.update(1)
            return 0.0
        loss_value = total_loss.item()
        self.last_metric_sum = self.metric_sum.item()
        if self.pbar is not None:
            self.pbar.update(1)
            self.pbar.set_postfix(loss=f"{loss_value:.4f}")
        return loss_value


def replace_one(args, run):
    if args.parallel or args.task!="classification" or args.augmentation!="none" or args.total_steps is not None:
        raise ValueError("Replace-one supports controlled single-process, epoch-budget classification with augmentation none")
    if not 0<=args.fork_epoch<args.total_epoch:
        raise ValueError("fork_epoch must precede the final epoch")
    if args.resume: raise ValueError("Resume individual replace-one branches separately")
    base=deepcopy(args);base.branch_name="base";base.save_initial=True; base.eval=True
    epochs=set(range(base.eval_every,base.total_epoch+1,base.eval_every)) if base.eval_every else set()
    epochs.update([base.fork_epoch,base.total_epoch,*base.protocol.get("prefix_eval_epochs",[])]);base.checkpoint_epochs=sorted(epochs)
    result=run(base)
    # Each pair shares the same base initialization, sampler sequence and RNG at the fork.
    pool=result["unused"]
    count=args.replacements_per_base or 4
    if pool is None or len(pool)<count:
        raise ValueError("Replace-one requires an unused training pool of sufficient size")
    rng=np.random.default_rng((args.replacement_seed or 2027)+args.seed)
    for i,index in enumerate(rng.choice(pool,count,replace=False)):
        branch=deepcopy(args);branch.branch_name=f"replace_{i:02d}";branch.replacement_id=i
        branch.replace_slot=int(rng.integers(result["N"]));branch.replacement_index=int(index)
        branch.fork_checkpoint=str(Path(result["logdir"])/"checkpoints.pth")
        branch.fork_checkpoint_key=f"epoch_{args.fork_epoch:04d}"
        branch.pair_base=result["logdir"];branch.eval=True;branch.checkpoint_epochs=base.checkpoint_epochs
        run(branch)
