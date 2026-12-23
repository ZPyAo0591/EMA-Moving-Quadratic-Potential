from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from typing import Mapping

import torch


@dataclass
class HookContext:
    model: torch.nn.Module
    emas: Mapping = field(default_factory=dict)
    betas: Mapping = field(default_factory=dict)
    step: int = 0
    epoch: int = 0
    payload: dict = field(default_factory=dict)


def parameters(model):
    if isinstance(model, (torch.nn.DataParallel, torch.nn.parallel.DistributedDataParallel)):
        model = model.module

    return dict(model.named_parameters())


@torch.no_grad()
def squared_distance(left, right, *, dtype, block_size):
    """Global squared L2 distance with bounded temporary tensors."""
    if left.keys() != right.keys():
        raise ValueError("Parameter names differ")

    totals = {}

    for name, p in left.items():
        q = right[name]

        if p.shape != q.shape:
            raise ValueError(f"Parameter shape differs: {name}")

        x = p.detach().reshape(-1)
        y = q.detach().reshape(-1)

        if x.device not in totals:
            totals[x.device] = torch.zeros((), device=x.device, dtype=torch.float64)

        for start in range(0, x.numel(), block_size):
            a = x[start:start + block_size].to(dtype=dtype)
            b = y[start:start + block_size].to(device=x.device, dtype=dtype)
            delta = a - b
            totals[x.device].add_(delta.square().sum(dtype=dtype))

    return sum(total.item() for total in totals.values())


class BaseHook(ABC):
    @abstractmethod
    def settings(self):
        """Return checkpoint-compatible configuration."""

    @abstractmethod
    def on_train_begin(self, context):
        """Initialize the collector."""

    @abstractmethod
    def before_optimizer_step(self, context):
        """Prepare for an optimizer attempt."""

    @abstractmethod
    def after_optimizer_step(self, context):
        """Measure the successful online update."""

    @abstractmethod
    def after_ema_update(self, context):
        """Compute and return result records."""

    @abstractmethod
    def on_step_skipped(self, context):
        """Release temporary state after a skipped attempt."""

    @abstractmethod
    def state_dict(self):
        """Return only the small persistent research state."""

    @abstractmethod
    def load_state_dict(self, state, context):
        """Restore and validate the research state."""
