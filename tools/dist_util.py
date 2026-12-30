"""Distributed training helpers for Python and torchrun launches."""

import os
from datetime import timedelta
from collections.abc import Iterable

import torch
import torch.distributed as dist


def _is_dist_initialized() -> bool:
    return dist.is_available() and dist.is_initialized()


def setup_dist() -> None:
    """Initialize the process group when launched with torchrun."""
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
    if torch.cuda.is_available():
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

    dist.init_process_group(backend=backend, init_method="env://", timeout=timedelta(hours=4))


def cleanup_dist() -> None:
    """Destroy the process group if it was initialized."""
    if _is_dist_initialized():
        dist.destroy_process_group()


def is_main_process() -> bool:
    """Return whether this is global rank zero or a standalone process."""
    return not _is_dist_initialized() or dist.get_rank() == 0


def dist_barrier() -> None:
    """Wait for all ranks when a process group is active."""
    if _is_dist_initialized():
        dist.barrier()


def dev() -> torch.device:
    """Return the CUDA device selected for this process, or CPU."""
    if torch.cuda.is_available():
        return torch.device("cuda", torch.cuda.current_device())
    return torch.device("cpu")


@torch.no_grad()
def sync_params(params: Iterable[torch.Tensor]) -> None:
    """Broadcast parameters from global rank zero to every rank."""
    if not _is_dist_initialized():
        return

    for param in params:
        dist.broadcast(param, src=0)