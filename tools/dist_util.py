"""Distributed and accelerator helpers for NVIDIA GPU (CUDA), AWS Trainium (XLA), and CPU."""

from __future__ import annotations

from contextlib import nullcontext
import os
from datetime import timedelta
from collections.abc import Iterable

import torch
import torch.distributed as dist

_DEVICE_PREF = "xla"
_HOST_GROUP = None


def _xla_model():
    try:
        import torch_xla.core.xla_model as xm
        return xm
    except ImportError:
        return None


def set_device_preference(pref: str = "xla") -> None:
    """Set preferred accelerator backend: auto, cuda, xla, or cpu."""
    global _DEVICE_PREF
    if pref not in ("auto", "cuda", "xla", "cpu"):
        raise ValueError(f"Unsupported device preference: {pref!r}")
    _DEVICE_PREF = pref
    if pref == "xla" or (pref == "auto" and not torch.cuda.is_available() and _xla_model() is not None):
        os.environ.setdefault("PJRT_DEVICE", "NEURON")
        os.environ.setdefault("NEURON_CC_FLAGS", "--optlevel=1 --auto-cast=none")
        os.environ.setdefault("NEURON_RT_STOCHASTIC_ROUNDING_EN", "0")


def _is_dist_initialized() -> bool:
    return dist.is_available() and dist.is_initialized()


def setup_dist() -> None:
    """Initialize the process group when launched with torchrun (NCCL on CUDA, XLA on Trainium, Gloo on CPU)."""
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
    if _DEVICE_PREF == "xla" and _xla_model() is None:
        raise RuntimeError("Requested XLA, but torch_xla is not installed.")
    if _DEVICE_PREF != "xla" and _DEVICE_PREF != "cpu" and torch.cuda.is_available():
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
    elif is_xla():
        import torch_xla.distributed.xla_backend  # noqa: F401
        backend = "xla"

    dist.init_process_group(backend=backend, init_method="xla://" if backend == "xla" else "env://",
                            timeout=timedelta(hours=4))
    if backend != "gloo":
        # Rank-zero evaluation/checkpointing must not introduce XLA/NCCL collectives.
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
    """Return the active CUDA, Trainium (XLA), or CPU device."""
    if _DEVICE_PREF == "cpu":
        return torch.device("cpu")
    if _DEVICE_PREF == "cuda":
        if not torch.cuda.is_available():
            raise RuntimeError("Requested --device cuda, but CUDA is not available.")
        return torch.device("cuda", torch.cuda.current_device())
    if _DEVICE_PREF == "xla":
        xm = _xla_model()
        if xm is None:
            raise RuntimeError("Requested --device xla, but torch_xla is not installed.")
        return xm.xla_device()

    # auto: prefer CUDA -> Trainium (XLA) -> CPU
    if torch.cuda.is_available():
        return torch.device("cuda", torch.cuda.current_device())
    xm = _xla_model()
    if xm is not None:
        return xm.xla_device()
    return torch.device("cpu")


def is_xla(device: torch.device | None = None) -> bool:
    """Return True when the given (or active) device is an XLA/Trainium device."""
    if device is not None:
        return torch.device(device).type == "xla"
    return (_DEVICE_PREF == "xla" or (_DEVICE_PREF == "auto" and not torch.cuda.is_available())) and _xla_model() is not None


def mark_step(device: torch.device | None = None) -> None:
    """Flush queued XLA/Trainium operations; no-op on CUDA and CPU."""
    if device is not None and torch.device(device).type != "xla":
        return
    xm = _xla_model()
    if xm is not None and (device is not None or is_xla()):
        xm.mark_step()


def save(obj, path, device: torch.device | None = None) -> None:
    """Save checkpoints safely across CUDA, CPU, and XLA/Trainium."""
    xm = _xla_model()
    if xm is not None and (is_xla(device) if device is not None else is_xla()):
        xm.save(obj, path)
    else:
        torch.save(obj, path)


def autocast(device: torch.device, *, dtype=None, enabled: bool = True):
    """Use BF16 autocast on XLA while retaining FP32 model/EMA weights."""
    dev_type = torch.device(device).type
    if not enabled:
        return nullcontext()
    if dev_type == "xla":
        if dtype not in (None, torch.bfloat16):
            raise ValueError("XLA mixed precision requires --precision bf16")
        return torch.autocast(device_type="xla", dtype=torch.bfloat16)
    kwargs = {"enabled": enabled}
    if dtype is not None:
        kwargs["dtype"] = dtype
    return torch.autocast(device_type=dev_type, **kwargs)


def set_xla_seed(seed: int) -> None:
    xm = _xla_model()
    if xm is not None and is_xla():
        xm.set_rng_state(int(seed))


def get_xla_rng_state():
    xm = _xla_model()
    if xm is not None and is_xla():
        return xm.get_rng_state()
    return None


def set_xla_rng_state(state) -> None:
    if state is None:
        return
    xm = _xla_model()
    if xm is not None and is_xla():
        xm.set_rng_state(state)


@torch.no_grad()
def sync_params(params: Iterable[torch.Tensor]) -> None:
    """Broadcast parameters from global rank zero to every rank."""
    if not _is_dist_initialized():
        return

    for param in params:
        dist.broadcast(param, src=0)
