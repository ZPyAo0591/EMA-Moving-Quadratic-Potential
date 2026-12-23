"""EMA-MQP scalar hooks. Importing this module does not modify the Trainer."""

from .base import BaseHook, HookContext
from .manager import HookManager, load_notebook_data, validate_notebook_trace
from .memory import MemoryHook
from .storage import export_scalar_trace, read_archive, read_scalar_trace

__all__ = [
    'BaseHook',
    'HookContext',
    'HookManager',
    'MemoryHook',
    'read_archive',
    'read_scalar_trace',
    'load_notebook_data',
    'validate_notebook_trace',
    'export_scalar_trace',
]
