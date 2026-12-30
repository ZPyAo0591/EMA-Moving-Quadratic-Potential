"""Distributed and accelerator helpers for CUDA and CPU."""

from __future__ import annotations

from contextlib import nullcontext
import os
from datetime import timedelta
from collections.abc import Iterable

import torch
import torch.distributed as dist

_DEVICE_PREF = "auto"
_HOST_GROUP = None


def set_device_preference(pref: str = "auto") -> None:
    global _DEVICE_PREF
    if pref not in ("auto", "cuda", "cpu"):
        raise ValueError(f"Unsupported device preference: {pref!r}")
    _DEVICE_PREF = pref


def _is_dist_initialized() -> bool:
    return dist.is_available() and dist.is_initialized()


def setup_dist() -> None:
    """Initialize the process group when launched with torchrun (NCCL on CUDA, Gloo on CPU)."""
    global _HOST_GROUP
    if _is_dist_initialized():
        return

    rank = os.environ.get("RANK")
    world_size = os.environ.get("WORLD_SIZE")

    if rank is None and world_size is None:
        return
    if rank is None or world_size is None:
        raise RuntimeError("RANK and WORLD_SIZE must be set together.")
    if not dist.is_available():
        raise RuntimeError("This PyTorch build does not support distributed training.")

    backend = "gloo"
    if _DEVICE_PREF == "cuda" and not torch.cuda.is_available():
        raise RuntimeError("Requested CUDA, but CUDA is not available.")
    if _DEVICE_PREF != "cpu" and torch.cuda.is_available():
        local_rank = os.environ.get("LOCAL_RANK")
        if local_rank is None:
            raise RuntimeError("LOCAL_RANK must be set for distributed CUDA training.")

        device_index = int(local_rank)
        device_count = torch.cuda.device_count()
        if not 0 <= device_index < device_count:
            raise RuntimeError(
                f"LOCAL_RANK={device_index} is invalid with {device_count} "
                "visible CUDA devices."
            )

        torch.cuda.set_device(device_index)
        backend = "nccl"
    dist.init_process_group(backend=backend, init_method="env://",
                            timeout=timedelta(hours=4))
    if backend != "gloo":
        # Rank-zero evaluation/checkpointing must not introduce NCCL collectives.
        _HOST_GROUP = dist.new_group(backend="gloo", timeout=timedelta(hours=24))


def host_group():
    """Process group for CPU tensors and Python objects."""
    return _HOST_GROUP


def cleanup_dist() -> None:
    """Destroy the process groups if initialized."""
    global _HOST_GROUP
    if _is_dist_initialized():
        if _HOST_GROUP is not None:
            dist.destroy_process_group(_HOST_GROUP)
        dist.destroy_process_group()
    _HOST_GROUP = None


def is_main_process() -> bool:
    """Return whether this is global rank zero or a standalone process."""
    return not _is_dist_initialized() or dist.get_rank() == 0


def dist_barrier() -> None:
    """Wait for all ranks when a process group is active."""
    if _is_dist_initialized():
        dist.barrier(group=host_group())


def dev() -> torch.device:
    if _DEVICE_PREF == "cpu":
        return torch.device("cpu")
    if torch.cuda.is_available():
        return torch.device("cuda", torch.cuda.current_device())
    if _DEVICE_PREF == "cuda":
        raise RuntimeError("Requested --device cuda, but CUDA is not available.")
    return torch.device("cpu")


def mark_step(device: torch.device | None = None) -> None:
    pass


def save(obj, path, device: torch.device | None = None) -> None:
    torch.save(obj, path)


def autocast(device: torch.device, *, dtype=None, enabled: bool = True):
    if not enabled:
        return nullcontext()
    kwargs = {"enabled": enabled}
    if dtype is not None:
        kwargs["dtype"] = dtype
    return torch.autocast(device_type=torch.device(device).type, **kwargs)


@torch.no_grad()
def sync_params(params: Iterable[torch.Tensor]) -> None:
    """Broadcast parameters from global rank zero to every rank."""
    if not _is_dist_initialized():
        return

    for param in params:
        dist.broadcast(param, src=0)
