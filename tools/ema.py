"""Passive EMA bank; update only after a successful optimizer update.

Algorithm 1, Proposition E.5 of the accompanying paper.
"""
import math
from copy import deepcopy

import torch
from . import dist_util
from .utils import unwrap_model


def calibrated_update_weight(N, b):
    if not 1 <= b <= N or N < 2:
        raise ValueError("EMA calibration requires 2 <= N and 1 <= b <= N")
    return 2.0 * b / (N + b)


def gamma_regret(N, b):
    if not 1 <= b <= N or N < 2:
        raise ValueError("EMA calibration requires 2 <= N and 1 <= b <= N")
    return ((math.sqrt(11.0) - math.sqrt(2.0)) / 3.0) * math.sqrt(1.0 + b / N)


class EMA:
    def __init__(self, model, decay=None, buffers="copy", *, method="constant", N=None, b=None, name=None):
        if method == "constant" and (decay is None or not 0 <= decay < 1):
            raise ValueError("Constant EMA decay must be in [0, 1)")
        if buffers not in ("copy", "ema"):
            raise ValueError("Invalid EMA buffer policy")
        if method not in ("constant", "risk_minimax", "regret_minimax", "calibrated_constant", "averaging_only", "calibration_only", "no_lr_scaling", "one_epoch_calibration", "e4_schedule"):
            raise ValueError(f"Unknown EMA method: {method}")
        self.method = method
        self.decay = decay
        self.buffers = buffers
        self.N, self.b = N, b
        self.delta = None if method == "constant" else calibrated_update_weight(N, b)
        if method == "one_epoch_calibration":
            self.delta = -math.expm1(-b / N)
        self.gamma = gamma_regret(N, b) if method == "regret_minimax" else 1.0
        self.name = name or (f"ema_{float(decay)}" if method == "constant" else method)
        self.lr_max = self.clock = 0.0
        self.steps = 0
        self.beta = float(decay) if method == "constant" else 1.0
        src_model = unwrap_model(model)
        first_param = next(src_model.parameters(), None)
        if first_param is not None and first_param.device.type == "xla":
            dist_util.mark_step(first_param.device)
        self.ema_model = deepcopy(src_model).eval().requires_grad_(False)
        if first_param is not None and first_param.device.type == "xla":
            dist_util.mark_step(first_param.device)

    def rate(self, lr):
        if self.method == "constant":
            return 1 - self.decay
        if self.method == "calibrated_constant":
            return self.delta
        if lr is None or lr < 0 or not math.isfinite(lr):
            raise ValueError("Dynamic EMA requires the actual nonnegative optimizer LR")
        self.lr_max = max(self.lr_max, lr)
        if lr == 0:
            return 0.0
        a = 1.0 if self.method == "no_lr_scaling" else math.sqrt(lr / self.lr_max)
        self.clock += a
        early = a / self.clock
        if self.method == "e4_schedule":
            return min(1.0, max(early, a * self.delta))
        late = (a / self.clock) * self.gamma * math.sqrt(self.delta * self.clock)
        if self.method == "averaging_only":
            return min(1.0, early)
        if self.method == "calibration_only":
            return min(1.0, late)
        return min(1.0, max(early, late))

    @torch.no_grad()
    def update(self, model, lr=None):
        online = unwrap_model(model)
        rate = self.rate(lr)
        self.beta = 1 - rate
        self.steps += 1
        if rate == 0:
            return self.beta
        first_param = next(self.ema_model.parameters(), None)
        is_xla = first_param is not None and first_param.device.type == "xla"
        rate_tensor = torch.tensor(rate, device="cpu", dtype=torch.float32).to(first_param.device) if is_xla else None
        for average, current in zip(self.ema_model.parameters(), online.parameters(), strict=True):
            average.lerp_(current, rate_tensor.to(average.dtype) if is_xla else rate)
        for average, current in zip(self.ema_model.buffers(), online.buffers(), strict=True):
            if self.buffers == "ema" and average.is_floating_point():
                average.lerp_(current, rate_tensor.to(average.dtype) if is_xla else rate)
            else:
                average.copy_(current)
        return self.beta

    def state_dict(self):
        return {"model": self.ema_model.state_dict(), "decay": self.decay, "method": self.method,
                "name": self.name, "buffers": self.buffers, "N": self.N, "b": self.b,
                "lr_max": self.lr_max, "clock": self.clock, "steps": self.steps, "beta": self.beta}

    def load_state_dict(self, state):
        for key in ("decay", "method", "name", "buffers", "N", "b"):
            if key in state and state[key] != getattr(self, key):
                raise ValueError(f"EMA checkpoint {key} does not match {self.name}")
        self.ema_model.load_state_dict(state["model"])
        for key in ("lr_max", "clock", "steps", "beta"):
            if key in state:
                setattr(self, key, state[key])


def build_emas(args, model, N, b):
    bank = [EMA(model, decay) for decay in args.ema_decay]
    raw_methods = list(getattr(args, "ema_methods", ()) or ())
    methods = []
    for method in raw_methods:
        expanded = ("risk_minimax", "regret_minimax") if method == "ours" else (method,)
        for item in expanded:
            if item not in methods:
                methods.append(item)
    if getattr(args, "protocol", {}).get("ema", {}).get("include_calibrated_decay") and "calibrated_constant" not in methods:
        methods.append("calibrated_constant")
    if not methods:
        return bank
    for method in methods:
        bank.append(EMA(model, method=method, N=N, b=b))
    if len({e.name for e in bank}) != len(bank):
        raise ValueError("Duplicate EMA names")
    return bank
