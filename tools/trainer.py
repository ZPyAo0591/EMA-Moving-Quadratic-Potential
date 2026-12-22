from contextlib import nullcontext
from itertools import islice

import torch


class Trainer:
    def __init__(
        self, args, device, model, ema_models, optimizer,
        train_loader, pbar=None, *, criterion,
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

        self.grad_accumulation = args.grad_accumulation
        self.datalooper = None
        self.hidden = None
        self.did_step = False
        self.last_count = 0
        self.last_metric_sum = 0.0
        self.scaler = torch.amp.GradScaler(
            device.type, enabled=args.amp and args.precision == torch.float16
        )

    def __len__(self):
        return (len(self.train_loader) + self.grad_accumulation - 1) // self.grad_accumulation

    def set_epoch(self):
        self.datalooper = iter(self.train_loader)
        self.hidden = None

    def _compute_loss(self, inputs, targets):
        output, target, hidden = self.criterion.get_output_and_target(
            self.model, inputs, targets, self.hidden
        )
        self.hidden = tuple(state.detach() for state in hidden) if hidden is not None else None
        loss = self.criterion(output, target)
        with torch.no_grad():
            if self.criterion.task == "classification":
                self.metric_sum += output.argmax(dim=1).eq(target).sum()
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

    def train_step(self, step):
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
                with torch.autocast(self.device.type, dtype=self.args.precision, enabled=self.args.amp):
                    inputs = inputs.to(self.device, non_blocking=True)
                    loss = self._compute_loss(inputs, targets) * (count / self.last_count)
                self.scaler.scale(loss).backward()
            total_loss += loss.detach().float()

        self.did_step = self._step_optimizers()
        if self.did_step:
            for ema in self.ema_models:
                ema.update(self.model)

        loss_value = total_loss.item()
        self.last_metric_sum = self.metric_sum.item()
        if self.pbar is not None:
            self.pbar.update(1)
            self.pbar.set_postfix(loss=f"{loss_value:.4f}")
        return loss_value
