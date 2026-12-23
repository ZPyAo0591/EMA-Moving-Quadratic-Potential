import copy
import math

import torch

from .base import BaseHook, parameters, squared_distance


class MemoryHook(BaseHook):
    """Full-parameter scalar measurements; no model or gradient persistence."""

    def __init__(
        self,
        ema_ids=None,
        *,
        snapshot_device="model",
        reduction_dtype=torch.float32,
        block_size=1_048_576
    ):
        if snapshot_device not in ("model", "cpu"):
            raise ValueError("Invalid snapshot device")

        if reduction_dtype not in (torch.float32, torch.float64) or block_size < 1:
            raise ValueError("Invalid reduction configuration")

        self.ema_ids = None if ema_ids is None else tuple(ema_ids)
        self.snapshot_device = snapshot_device
        self.reduction_dtype = reduction_dtype
        self.block_size = block_size

        self.state = {}
        self.old = None
        self.update_sq = None
        self.pre_lag = None

    def settings(self):
        return dict(
            ema_ids=None if self.ema_ids is None else list(map(str, self.ema_ids)),
            snapshot_device=self.snapshot_device,
            reduction_dtype=str(self.reduction_dtype),
            block_size=self.block_size,
        )

    def _distance(self, p, q):
        value = squared_distance(
            p, q, dtype=self.reduction_dtype, block_size=self.block_size,
        )

        if not math.isfinite(value):
            raise FloatingPointError("Nonfinite parameter distance")

        return value

    def _validate_ema(self, context, key):
        p = parameters(context.model)
        q = parameters(context.emas[key])

        if p.keys() != q.keys() or any(p[n].shape != q[n].shape for n in p):
            raise ValueError("EMA parameter layout differs")

        return p, q

    def on_train_begin(self, context):
        if not context.emas:
            raise ValueError("MemoryHook requires an EMA model")

        if self.ema_ids is None:
            ids = [min(context.emas, key=lambda k: abs(float(context.betas[k]) - .99))]
        else:
            ids = list(self.ema_ids)

        if not ids or len(set(map(str, ids))) != len(ids) or not set(ids) <= set(context.emas):
            raise ValueError("Invalid EMA IDs")

        for key in ids:
            p, q = self._validate_ema(context, key)

            if any(not torch.equal(p[n].detach(), q[n].detach()) for n in p):
                raise ValueError("EMA must be initialized to the online model")

            self.state[key] = dict(
                age=0., mass=1., retention=1., bound=0., potential=0., energy=0.,
            )

    @torch.no_grad()
    def before_optimizer_step(self, context):
        self.old = {
            n: p.detach().to(
                device=p.device if self.snapshot_device == "model" else "cpu",
                copy=True,
            )
            for n, p in parameters(context.model).items()
        }

    @torch.no_grad()
    def after_optimizer_step(self, context):
        p = parameters(context.model)

        try:
            self.update_sq = self._distance(p, self.old)
        finally:
            self.old = None

        self.pre_lag = {
            key: self._distance(p, parameters(context.emas[key]))
            for key in self.state
        }

    @torch.no_grad()
    def after_ema_update(self, context):
        p = parameters(context.model)
        u = math.sqrt(self.update_sq)
        rows = []

        for key, s in self.state.items():
            b = float(context.betas[key])
            if not 0 <= b <= 1:
                raise ValueError("Invalid applied EMA beta")

            pre = self.pre_lag[key]
            lag = self._distance(p, parameters(context.emas[key]))

            s.update(
                age=b * (s["age"] + 1),
                mass=b * b * s["mass"] + (1 - b) ** 2,
                retention=b * s["retention"],
                bound=b * (s["bound"] + u),
                potential=b * s["potential"] + b * (1 - b) * pre / 2,
                energy=b * s["energy"] + b * (1 - b) * self.update_sq,
            )

            rows.append(dict(
                step=context.step,
                epoch=context.epoch,
                epoch_step=int(context.payload.get("epoch_step", -1)),
                examples_or_tokens=int(context.payload.get("examples_or_tokens", -1)),
                ema_id=str(key),
                beta=b,
                update_norm=u,
                update_sq=self.update_sq,
                lag_norm=math.sqrt(lag),
                lag_sq=lag,
                pre_lag_sq=pre,
                historical=s["potential"],
                covariance_trace=2 * s["potential"],
                moving_pre=pre / 2,
                moving_post=lag / 2,
                bound=s["bound"],
                recurrence_residual=lag - b * b * pre,
                mean_age=s["age"],
                weight_sq_mass=s["mass"],
                ess=1 / s["mass"],
                initial_retention=s["retention"],
                spectral_energy=s["energy"],
            ))

        self.on_step_skipped(context)
        return rows

    def on_step_skipped(self, context):
        self.old = None
        self.update_sq = None
        self.pre_lag = None

    def state_dict(self):
        if self.old is not None or self.update_sq is not None:
            raise RuntimeError("Cannot checkpoint an unfinished step")
        return copy.deepcopy(self.state)

    def load_state_dict(self, state, context):
        if not state or not set(state) <= set(context.emas):
            raise ValueError("Checkpoint EMA IDs do not match")

        if self.ema_ids is not None and tuple(state) != self.ema_ids:
            raise ValueError("Selected EMA IDs changed")

        for key in state:
            self._validate_ema(context, key)

        self.state = copy.deepcopy(state)
