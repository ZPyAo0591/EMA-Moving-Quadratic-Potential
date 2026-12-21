import torch
from copy import deepcopy
from .utils import unwrap_model


class EMA:
    def __init__(self, model, decay, buffers="copy"):
        if not 0 <= decay < 1:
            raise ValueError("EMA decay must be in [0, 1)")
        if buffers not in ("copy", "ema"):
            raise ValueError("EMA buffer policy must be 'copy' or 'ema'")

        self.decay = decay
        self.buffers = buffers
        self.ema_model = deepcopy(unwrap_model(model)).eval().requires_grad_(False)

    @torch.no_grad()
    def update(self, model):
        online = unwrap_model(model)
        rate = 1 - self.decay
        for average, current in zip(self.ema_model.parameters(), online.parameters(), strict=True):
            average.lerp_(current, rate)

        for average, current in zip(self.ema_model.buffers(), online.buffers(), strict=True):
            if self.buffers == "ema" and average.is_floating_point():
                average.lerp_(current, rate)
            else:
                average.copy_(current)

    def state_dict(self):
        return {"model": self.ema_model.state_dict(), "decay": self.decay}

    def load_state_dict(self, state):
        if state.get("decay", self.decay) != self.decay:
            raise ValueError(f"EMA checkpoint decay does not match {self.decay:g}")
        self.ema_model.load_state_dict(state["model"])
