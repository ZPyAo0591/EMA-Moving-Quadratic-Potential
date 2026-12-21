from contextlib import nullcontext

import torch


class Trainer:
    def __init__(
        self, args, device, model, ema_model, optimizer,
        train_loader, pbar=None, *, criterion,
    ):
        self.args = args
        self.device = device
        self.model = model
        self.ema_model = ema_model
        self.optimizer = optimizer
        self.train_loader = train_loader
        self.pbar = pbar
        self.criterion = criterion

        self.grad_accumulation = args.grad_accumulation
        self.datalooper = None
        self.hidden = None
        self.did_step = False
        self.scaler = torch.amp.GradScaler(
            device.type, enabled=args.amp and args.precision == torch.float16
        )

    def __len__(self):
        return (len(self.train_loader) + self.grad_accumulation - 1) // self.grad_accumulation

    def set_epoch(self):
        self.datalooper = iter(self.train_loader)
        self.hidden = None

    def _get_next_batch(self):
        inputs, targets = next(self.datalooper)
        return inputs.to(self.device, non_blocking=True), targets

    def _compute_loss(self, inputs, targets):
        output, target, hidden = self.criterion.get_output_and_target(
            self.model, inputs, targets, self.hidden
        )
        self.hidden = tuple(state.detach() for state in hidden) if hidden is not None else None
        return self.criterion(output, target)

    def _apply_gradient_clipping(self):
        if self.args.grad_clip:
            self.scaler.unscale_(self.optimizer)
            parameters = [p for group in self.optimizer.param_groups for p in group["params"]]
            torch.nn.utils.clip_grad_norm_(parameters, self.args.grad_clip)

    def _update_ema(self):
        if self.ema_model is not None:
            self.ema_model.update(self.model)

    def train_step(self, step):
        self.did_step = False
        remaining = len(self.train_loader) - step * self.grad_accumulation
        num_batches = min(self.grad_accumulation, remaining)
        if num_batches <= 0:
            raise StopIteration

        self.model.train()
        self.model.zero_grad(set_to_none=True)
        total_loss = torch.zeros((), device=self.device, dtype=torch.float32)

        for batch_idx in range(num_batches):
            sync_context = (
                self.model.no_sync() if self.args.parallel and batch_idx < num_batches - 1
                else nullcontext()
            )
            with sync_context:
                with torch.autocast(self.device.type, dtype=self.args.precision, enabled=self.args.amp):
                    loss = self._compute_loss(*self._get_next_batch()) / num_batches
                self.scaler.scale(loss).backward()
            total_loss += loss.detach().float()

        self._apply_gradient_clipping()
        previous_scale = self.scaler.get_scale()
        self.scaler.step(self.optimizer)
        self.scaler.update()
        self.did_step = self.scaler.get_scale() >= previous_scale

        if self.did_step:
            self._update_ema()

        loss_value = total_loss.item()
        if self.pbar is not None:
            self.pbar.update(1)
            self.pbar.set_postfix(loss=f"{loss_value:.4f}")
        return loss_value