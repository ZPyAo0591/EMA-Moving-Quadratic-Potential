import copy
import hashlib
import uuid
import warnings
from pathlib import Path

import numpy as np

from .memory import MemoryHook
from .storage import (
    SCHEDULE,
    SCHEDULE_VERSION,
    ScalarStore,
    digest,
    read_archive,
    select_ema,
    validate_history
)


def normalize_notebook_protocol(protocol):
    if protocol is None:
        return None

    p = {k: int(protocol[k]) for k in ('nominal_steps_per_epoch', 'total_epoch', 'world_size', 'seed')}

    if min(p['nominal_steps_per_epoch'], p['total_epoch']) < 1:
        raise ValueError('Expected a positive epoch budget')

    if p['world_size'] != 1 or protocol['ema_buffer_policy'] != 'copy':
        raise ValueError('Notebook requires a single process with copied buffers')

    p.update(ema_id=str(protocol.get('ema_id', '0.99')), ema_buffer_policy='copy')
    return p


def schedule_protocol(p, eval_every):
    if eval_every is None:
        return None

    if not p or int(eval_every) < 1:
        raise ValueError('Schedule comparison requires the notebook protocol and eval_every > 0')

    return dict(version=SCHEDULE_VERSION, schedules=['linear', 'cosine'],
                beta_min=.985, beta_max=.995, reference_beta=.99,
                eval_every=int(eval_every), nominal_steps_per_epoch=p['nominal_steps_per_epoch'],
                total_steps=p['nominal_steps_per_epoch'] * p['total_epoch'],
                successful_updates_only=True, ema_initialized_to_online=True)


class HookManager:
    """Drive one MemoryHook at successful optimizer boundaries, not microbatches."""

    def __init__(
        self,
        hooks,
        *,
        task,
        dataset,
        model_name,
        results_dir='results',
        run_id=None,
        run_dir=None,
        flush_every=4096,
        compressed=False,
        resume_state=None,
        quarantine_extra=False,
        notebook_protocol=None,
        schedule_eval_every=None,
        config_path=None
    ):
        self.hook, = hooks

        if not isinstance(self.hook, MemoryHook):
            raise TypeError('Expected a single MemoryHook')

        self.protocol = normalize_notebook_protocol(notebook_protocol)
        self.schedule = schedule_protocol(self.protocol, schedule_eval_every)

        if self.schedule and (task, model_name, dataset) != ('classification', 'lenet', 'mnist'):
            raise ValueError('Schedule comparison is limited to LeNet/MNIST')

        cfg_hash = hashlib.sha256(Path(config_path).read_bytes()).hexdigest() if config_path else None
        self.signature = dict(task=task, dataset=dataset, model_name=model_name,
                              hook=self.hook.settings(), notebook_protocol=self.protocol,
                              schedule=self.schedule, config_sha256=cfg_hash)

        self.resume_state = copy.deepcopy(resume_state)
        self.quarantine_extra = quarantine_extra
        self.phase = 'new'
        self.step = 0
        self.skipped = 0

        if resume_state is not None:
            if self.schedule:
                raise ValueError('Cannot reconstruct scheduled EMA weights from scalars')

            if resume_state.get('version') != 5 or resume_state['signature'] != self.signature:
                raise ValueError('Incompatible research checkpoint')

            self.step = int(resume_state['step'])
            self.skipped = int(resume_state['skipped'])
            run_dir = run_dir or resume_state['run_dir']

        if run_dir is None:
            parts = [str(x) for x in (task, dataset, model_name, run_id or uuid.uuid4().hex)]
            if any(not x or x in ('.', '..') or '/' in x or chr(92) in x for x in parts):
                raise ValueError('Invalid results path component')
            run_dir = Path(results_dir).joinpath(*parts)

        self.storage = ScalarStore(run_dir, flush_every=flush_every, compressed=compressed,
                                   resume=resume_state is not None)

    def _expect(self, context, phase, offset=0):
        if self.phase != phase or context.step != self.step + offset:
            raise RuntimeError(f'Expected phase {phase}, step {self.step + offset}')

    def on_train_begin(self, context):
        self._expect(context, 'new')
        store = self.storage
        resume = self.resume_state

        if resume is None:
            self.hook.on_train_begin(context)
            self.ema_ids = list(map(str, self.hook.state))

            store.meta = dict(version=5, run_uuid=uuid.uuid4().hex, signature=self.signature,
                              ema_ids=self.ema_ids, parameter_only=True, skipped=0, closed=False,
                              ema_initialized_to_online=True, successful_updates_only=True,
                              schedule=self.schedule)

            if self.schedule:
                store.schedule = {k: np.empty(0, dtype=d) for k, d in SCHEDULE.items()}
        else:
            if store.meta['run_uuid'] != resume['run_uuid'] or store.meta['signature'] != self.signature:
                raise ValueError('Research directory does not match checkpoint')

            self.hook.load_state_dict(resume['hook'], context)
            self.ema_ids = list(map(str, self.hook.state))

            if self.ema_ids != store.meta['ema_ids']:
                raise ValueError('Changed EMA IDs')

            store.restore(self.step, resume['digest'], quarantine_extra=self.quarantine_extra)
            self.resume_state = None

        if self.protocol:
            key, = [k for k in self.hook.state if str(k) == self.protocol['ema_id']]
            if float(context.betas[key]) != .99:
                raise ValueError('Expected the beta=0.99 EMA')

        store.meta['skipped'] = self.skipped
        store.flush(force=True)
        self.phase = 'ready'

    def before_optimizer_step(self, context):
        self._expect(context, 'ready')

        if self.protocol:
            if not 1 <= context.epoch <= self.protocol['total_epoch']:
                raise ValueError('Invalid one-based epoch')

            for k in ('epoch_step', 'examples_or_tokens'):
                if int(context.payload.get(k, -1)) < 1:
                    raise ValueError(f'Notebook requires positive {k}')

        self.hook.before_optimizer_step(context)
        self.phase = 'before'

    def after_optimizer_step(self, context):
        self._expect(context, 'before', 1)
        self.hook.after_optimizer_step(context)
        self.phase = 'updated'

    def after_ema_update(self, context):
        self._expect(context, 'updated', 1)
        self.storage.append(self.hook.after_ema_update(context))
        self.step = context.step
        self.phase = 'ready'

    def on_step_skipped(self, context):
        self._expect(context, 'before')
        self.hook.on_step_skipped(context)
        self.phase = 'ready'
        self.on_preflight_skipped(context)

    def on_preflight_skipped(self, context):
        self._expect(context, 'ready')
        self.skipped += 1
        self.storage.meta['skipped'] = self.skipped

    def on_schedule_eval(self, context, *, linear, cosine):
        self._expect(context, 'ready')
        self.storage.append_schedule(context.epoch, self.step, float(linear), float(cosine))

    def on_epoch_end(self, context):
        self._expect(context, 'ready')
        self.storage.flush(force=True)

    def on_train_end(self, context):
        self._expect(context, 'ready')
        store = self.storage
        store.flush()
        store.meta['closed'] = True

        report = None
        if self.protocol:
            _, report = _inspect(store.columns, store.schedule, store.meta)
            store.meta['coverage'] = report

        store.flush(force=True)
        self.phase = 'closed'

        if report and not report['complete']:
            warnings.warn('; '.join(report['issues']), RuntimeWarning)

        return report

    def state_dict(self):
        if self.phase not in ('ready', 'closed') or self.schedule:
            raise RuntimeError('Checkpoint requires a completed step and no live ramp EMAs')

        self.storage.flush(force=True)
        validate_history(self.storage.columns, self.ema_ids, self.step)

        return dict(version=5, run_uuid=self.storage.meta['run_uuid'], step=self.step,
                    skipped=self.skipped, run_dir=str(self.storage.root.resolve()),
                    signature=copy.deepcopy(self.signature), hook=self.hook.state_dict(),
                    digest=digest(self.storage.columns))


def _inspect(columns, schedule, meta, cfg=None):
    sig = meta['signature']
    p = normalize_notebook_protocol(sig['notebook_protocol'])

    if not p:
        raise ValueError('Missing notebook protocol')

    trace = select_ema(columns, meta['ema_ids'], p['ema_id'])
    n, epochs = p['nominal_steps_per_epoch'], p['total_epoch']
    expected, actual = n * epochs, len(trace['step'])
    issues = []

    if not all(meta.get(k) is True for k in ('ema_initialized_to_online', 'parameter_only',
                                              'successful_updates_only', 'closed')):
        issues.append('Unfinished trace or missing protocol guarantees')

    if meta['skipped'] or actual != expected:
        issues.append(f"{actual}/{expected} successful steps; {meta['skipped']} skipped")

    if not np.array_equal(trace['epoch'], np.repeat(np.arange(1, epochs + 1), n)):
        issues.append('Missing or unexpected epochs')

    if not np.array_equal(trace['epoch_step'], np.tile(np.arange(1, n + 1), epochs)):
        issues.append('Missing or unexpected within-epoch steps')

    if not np.all(trace['beta'] == .99) or not np.all(trace['examples_or_tokens'] > 0):
        issues.append('Invalid beta or missing example/token counts')

    for k, a in trace.items():
        if a.dtype.kind == 'f' and (not np.isfinite(a).all() or (k != 'recurrence_residual' and np.any(a < 0))):
            issues.append(f'Invalid values: {k}')

    for k in ('update', 'lag'):
        if not np.allclose(trace[k + '_norm'] ** 2, trace[k + '_sq'], rtol=1e-11, atol=0):
            issues.append(f'Inconsistent {k} norm')

    if actual:
        b = trace['beta']
        recurrences = {
            'bound': (b, b * trace['update_norm']),
            'historical': (b, b * (1 - b) * trace['pre_lag_sq'] / 2),
            'spectral_energy': (b, b * (1 - b) * trace['update_sq']),
        }

        for k, (decay, increment) in recurrences.items():
            if not np.allclose(trace[k], decay * np.r_[0., trace[k][:-1]] + increment,
                               rtol=1e-11, atol=0):
                issues.append(f'Inconsistent {k} recurrence')

        if np.count_nonzero(trace['spectral_energy'] > 0) < min(3, actual):
            issues.append('Insufficient positive-energy observations')

    if cfg is not None:
        checks = dict(task=sig['task'], model=sig['model_name'], dataset=sig['dataset'],
                      seed=p['seed'], total_epoch=epochs)

        if any(cfg.get(k) != v for k, v in checks.items()) or .99 not in cfg['ema_decay']:
            issues.append('Trace does not match the run configuration')

        if cfg.get('world_size', 1) != 1 or cfg.get('resume'):
            issues.append('Notebook excludes resumed or distributed runs')

    if sig['schedule'] != meta['schedule'] or bool(schedule) != bool(meta['schedule']):
        issues.append('Missing or unexpected schedule data')

    if schedule:
        interval = meta['schedule']['eval_every']

        if meta['schedule'] != schedule_protocol(p, interval):
            issues.append('Invalid schedule protocol')

        if cfg is not None and (cfg['eval_every'] != interval or cfg['optim'] != 'adamw'):
            issues.append('Unexpected schedule configuration')

        targets = np.unique(np.r_[np.arange(interval, epochs + 1, interval), epochs])
        if not (np.array_equal(schedule['schedule_epoch'], targets) and
                np.array_equal(schedule['schedule_step'], targets * n)):
            issues.append('Missing or duplicated schedule evaluations')

        for k in ('schedule_linear_top1', 'schedule_cosine_top1'):
            a = schedule[k]
            if not np.all((0 <= a) & (a <= 100)):
                issues.append(f'Invalid Top-1: {k}')

    report = dict(complete=not issues, issues=issues, expected_steps=expected,
                  actual_steps=actual, ema_id=p['ema_id'], schedule_evals=len(schedule.get('schedule_epoch', [])))

    return trace, report


def validate_notebook_trace(run_dir, cfg=None):
    return _inspect(*read_archive(run_dir), cfg=cfg)[1]


def load_notebook_data(run_dir, cfg=None, *, config_path=None):
    columns, schedule, meta = read_archive(run_dir)
    trace, report = _inspect(columns, schedule, meta, cfg)

    if not report['complete']:
        raise ValueError('; '.join(report['issues']))

    expected = meta['signature']['config_sha256']
    if config_path and expected and hashlib.sha256(Path(config_path).read_bytes()).hexdigest() != expected:
        raise ValueError('config.yaml hash does not match the trace')

    return trace, schedule, meta
