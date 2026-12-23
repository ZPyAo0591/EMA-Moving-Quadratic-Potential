import json
import os
import csv
import hashlib
import tempfile
import uuid
from pathlib import Path

import numpy as np


SCHEMA = {
    "step": np.int64,
    "epoch": np.int64,
    "epoch_step": np.int64,
    "examples_or_tokens": np.int64,
    "ema_id": np.str_,
    "beta": np.float64,
    "update_norm": np.float64,
    "update_sq": np.float64,
    "lag_norm": np.float64,
    "lag_sq": np.float64,
    "pre_lag_sq": np.float64,
    "historical": np.float64,
    "covariance_trace": np.float64,
    "moving_pre": np.float64,
    "moving_post": np.float64,
    "bound": np.float64,
    "recurrence_residual": np.float64,
    "mean_age": np.float64,
    "weight_sq_mass": np.float64,
    "ess": np.float64,
    "initial_retention": np.float64,
    "spectral_energy": np.float64,
}


SCHEDULE = {
    "schedule_epoch": np.int64,
    "schedule_step": np.int64,
    "schedule_linear_top1": np.float64,
    "schedule_cosine_top1": np.float64,
}
SCHEDULE_VERSION = "linear_cosine_0985_0995_v1"


def _atomic(path, write):
    path = Path(path)

    with tempfile.NamedTemporaryFile(dir=path.parent, suffix=".tmp", delete=False) as f:
        tmp = Path(f.name)

        try:
            write(f)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            f.close()
            tmp.unlink(missing_ok=True)
            raise

    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def _check_columns(columns, schema):
    if len({columns[k].shape for k in schema}) != 1:
        raise ValueError("Inconsistent array lengths")

    for name, dtype in schema.items():
        a = columns[name]
        valid = a.dtype.kind == 'U' if dtype is np.str_ else a.dtype == np.dtype(dtype)

        if not valid or a.ndim != 1:
            raise ValueError(f"Invalid shape or dtype: {name}")

        if dtype is np.float64 and not np.isfinite(a).all():
            raise ValueError(f"Non-finite values in {name}")


def validate_history(columns, ids, step):
    if not ids or len(set(ids)) != len(ids) or step < 0:
        raise ValueError("Invalid EMA identifiers or step")

    if not np.array_equal(columns['step'], np.repeat(np.arange(1, step + 1), len(ids))):
        raise ValueError("Missing or duplicate optimizer steps")

    if not np.array_equal(columns['ema_id'], np.tile(np.asarray(ids, dtype=str), step)):
        raise ValueError("EMA identifiers or row order changed")


def archive_path(run_dir):
    p = Path(run_dir)
    if p.is_file():
        return p

    direct = p / 'scalar_trace.npz'
    nested = p / 'research' / direct.name

    if nested.exists() and direct.exists():
        raise ValueError('Ambiguous NPZ: both root and research contain a trace')

    return nested if nested.exists() else direct


def read_archive(run_dir):
    """Read the whole v5 archive. Never deserialize Python objects."""
    path = archive_path(run_dir)

    with np.load(path, allow_pickle=False) as z:
        meta = json.loads(str(z['meta_json'].item()))
        if meta['version'] != 5:
            raise ValueError('Expected a v5 trace')

        expected = set(SCHEMA) | {'meta_json'}
        if meta.get('schedule'):
            expected.update(SCHEDULE)

        if set(z.files) != expected or len(z.files) != len(expected):
            raise ValueError('Missing, duplicate or unknown NPZ key')

        columns = {k: z[k] for k in SCHEMA}
        schedule = {k: z[k] for k in SCHEDULE} if meta.get('schedule') else {}

    _check_columns(columns, SCHEMA)

    if schedule:
        _check_columns(schedule, SCHEDULE)

    validate_history(columns, meta['ema_ids'], meta['steps'])

    return columns, schedule, meta


def select_ema(columns, ids, ema_id):
    if ema_id is None:
        if len(ids) != 1:
            raise ValueError('Specify ema_id for a multi-EMA trace')
        ema_id = ids[0]

    i = ids.index(str(ema_id))
    return {k: a[i::len(ids)] for k, a in columns.items()}


def read_scalar_trace(run_dir, ema_id=None):
    columns, _, meta = read_archive(run_dir)
    return select_ema(columns, meta['ema_ids'], ema_id)


def digest(columns):
    h = hashlib.sha256()

    for k, a in sorted(columns.items()):
        h.update(k.encode())
        h.update(a.dtype.str.encode())
        h.update(memoryview(np.ascontiguousarray(a)).cast('B'))

    return h.hexdigest()


class ScalarStore:
    """One writer per run. Atomic refreshes replace the same file, not chunks."""

    def __init__(self, run_dir, *, flush_every=4096, compressed=False, resume=False):
        if flush_every < 1:
            raise ValueError('flush_every must be positive')

        self.root = Path(run_dir)
        self.path = self.root / 'scalar_trace.npz'
        self.flush_every = flush_every
        self.writer = np.savez_compressed if compressed else np.savez
        self.pending = []

        if resume:
            self.columns, self.schedule, self.meta = read_archive(self.path)
        else:
            self.columns = {k: np.empty(0, dtype=dtype) for k, dtype in SCHEMA.items()}
            self.schedule, self.meta = {}, {}
            self.root.mkdir(parents=True, exist_ok=False)

    def append(self, rows):
        if [r['ema_id'] for r in rows] != self.meta['ema_ids']:
            raise ValueError('Mismatched EMA record order')

        if any(r.keys() != SCHEMA.keys() for r in rows):
            raise ValueError('Unexpected record schema')

        self.pending.extend(rows)

        if len(self.pending) >= self.flush_every:
            self.flush()

    def append_schedule(self, epoch, step, linear, cosine):
        if not self.schedule:
            raise RuntimeError('Schedule metrics were not configured')

        if len(self.schedule['schedule_epoch']) and epoch <= self.schedule['schedule_epoch'][-1]:
            raise ValueError('Duplicate or out-of-order schedule evaluation')

        if not (0 <= linear <= 100 and 0 <= cosine <= 100):
            raise ValueError('Invalid Top-1 percentage')

        for k, v in zip(SCHEDULE, (epoch, step, linear, cosine), strict=True):
            self.schedule[k] = np.append(self.schedule[k], v)

    def flush(self, *, force=False):
        if not (force or self.pending) and self.path.exists():
            return

        if self.pending:
            self.columns = {
                k: np.concatenate((self.columns[k], np.asarray([r[k] for r in self.pending], dtype=d)))
                for k, d in SCHEMA.items()
            }
            self.pending.clear()

        self.meta['steps'] = len(self.columns['step']) // len(self.meta['ema_ids'])
        metadata = json.dumps(self.meta, allow_nan=False, sort_keys=True)

        _atomic(self.path, lambda f: self.writer(f, **self.columns, **self.schedule, meta_json=metadata))

    def restore(self, step, checksum, *, quarantine_extra=False):
        count = len(self.meta['ema_ids']) * step
        prefix = {k: v[:count].copy() for k, v in self.columns.items()}
        validate_history(prefix, self.meta['ema_ids'], step)

        if digest(prefix) != checksum:
            raise ValueError('Trace prefix does not match the checkpoint')

        if self.meta['steps'] > step:
            if not quarantine_extra:
                raise ValueError('Extra steps: set quarantine_extra=True to archive the discarded tail')

            import shutil
            backup = self.root / '_orphaned' / uuid.uuid4().hex
            backup.mkdir(parents=True)
            shutil.copy2(self.path, backup / self.path.name)

        self.columns = prefix
        self.meta.pop('coverage', None)
        self.meta['closed'] = False


def export_scalar_trace(run_dir, logdir, *, ema_id=None):
    """Optional offline bridge to the two unmodified CSV notebooks."""
    from .manager import load_notebook_data

    trace, schedule, meta = load_notebook_data(run_dir)
    p = meta['signature']['notebook_protocol']

    if ema_id is not None and str(ema_id) != p['ema_id']:
        raise ValueError('Only the validated representative EMA is exportable')

    root = Path(logdir)
    root.mkdir(parents=True, exist_ok=True)

    fields = ('step', 'epoch', 'epoch_step', 'ema_id', 'beta', 'update_norm',
              'lag_norm', 'examples_or_tokens')
    tables = {'scalar_trace': {k: trace[k] for k in fields}}
    docs = {'scalar_trace': dict(parameter_only=True, ema_initialized_to_online=True,
            successful_updates_only=True, world_size=1, traced_decays=[.99],
            nominal_steps_per_epoch=p['nominal_steps_per_epoch'],
            task=meta['signature']['task'], ema_buffer_policy='copy')}

    if schedule:
        tables['ema_schedule_metrics'] = dict(zip(('epoch', 'step', 'linear', 'cosine'),
                                                  (schedule[k] for k in SCHEDULE), strict=True))
        docs['ema_schedule'] = meta['schedule']

    paths = [root / f'{k}.csv' for k in tables] + [root / f'{k}_meta.json' for k in docs]

    if any(path.exists() for path in paths):
        raise FileExistsError('Existing legacy output; refusing to overwrite')

    for name, table in tables.items():
        with (root / f'{name}.csv').open('x', newline='', encoding='utf-8') as f:
            writer = csv.writer(f)
            writer.writerow(table.keys())
            writer.writerows(zip(*table.values(), strict=True))

    for name, doc in docs.items():
        with (root / f'{name}_meta.json').open('x', encoding='utf-8') as f:
            json.dump(doc, f, indent=2)
