"""Optional integration for the supplied repository. Use `python -m hooks.notebook`."""

import argparse
import math
import os
import random
from pathlib import Path

import numpy as np
import torch

from tools.ema import EMA
from tools.trainer import Trainer

from .base import HookContext
from .manager import HookManager
from .memory import MemoryHook


class ScheduleComparison:
    """Two live observation-only EMA predictors, not optimizer or checkpoint members."""

    def __init__(self, model, total_steps):
        self.total_steps = total_steps
        self.models = {name: EMA(model, .99) for name in ('linear', 'cosine')}

    @torch.no_grad()
    def update(self, model, step):
        if not 1 <= step <= self.total_steps:
            raise ValueError('Schedule step outside training horizon')

        t = (step - 1) / max(1, self.total_steps - 1)

        for name, ema in self.models.items():
            ramp = t if name == 'linear' else .5 * (1 - math.cos(math.pi * t))
            ema.decay = .985 + .010 * ramp
            ema.update(model)

    @torch.no_grad()
    def evaluate(self, trainer, loader, evaluate):
        # Run before normal evaluation. Restore the test DataLoader generator too:
        # it is separate from the CPU/CUDA global generators in datasets/vision.py.
        device = trainer.device
        devices = [device.index if device.index is not None else torch.cuda.current_device()] \
            if device.type == 'cuda' else []

        py_state, np_state = random.getstate(), np.random.get_state()
        generator = getattr(loader, 'generator', None)
        rng = generator.get_state() if generator is not None else None

        try:
            with torch.random.fork_rng(devices=devices):
                return {
                    name: float(evaluate(trainer.args, ema.ema_model, loader=loader,
                                         device=device, criterion=trainer.criterion,
                                         flow_matching=None)['top1'])
                    for name, ema in self.models.items()
                }
        finally:
            if generator is not None:
                generator.set_state(rng)

            random.setstate(py_state)
            np.random.set_state(np_state)


class NotebookTrainer(Trainer):
    """Specialize only the optimizer/EMA boundaries. Use on a fresh Trainer before epoch 1."""

    def __init__(
        self,
        trainer,
        *,
        compare=False,
        test_loader=None,
        evaluate=None,
        snapshot_device='model',
        reduction_dtype=torch.float64
    ):
        a = trainer.args

        if a.resume or a.parallel or a.world_size != 1 or trainer.datalooper is not None:
            raise ValueError('Notebook integration requires a fresh, single-process Trainer')

        super().__init__(a, trainer.device, trainer.model, trainer.ema_models,
                         trainer.optimizers, trainer.train_loader, criterion=trainer.criterion)
        self.scaler = trainer.scaler

        selected, = [e for e in self.ema_models if float(e.decay) == .99]
        self.selected = selected
        self.ctx = HookContext(self.model, {'0.99': selected.ema_model}, {'0.99': .99})
        self.test_loader, self.evaluate = test_loader, evaluate
        self.ramps = None

        if compare:
            if (a.task, a.model, a.dataset, a.optim) != ('classification', 'lenet', 'mnist', 'adamw'):
                raise ValueError('Ramps require the LeNet/MNIST AdamW baseline')

            if not a.eval or not a.eval_every or test_loader is None or evaluate is None:
                raise ValueError('Ramps require a test loader and periodic Top-1 evaluation')

            self.ramps = ScheduleComparison(self.model, len(self) * a.total_epoch)

        root = Path(a.logdir)
        if any((root / name).exists() for name in ('scalar_trace.csv', 'ema_schedule_metrics.csv')):
            raise FileExistsError('Do not combine notebook collectors in one run')

        protocol = dict(nominal_steps_per_epoch=len(self), total_epoch=a.total_epoch,
                        world_size=a.world_size, ema_buffer_policy=selected.buffers, seed=a.seed)

        hook = MemoryHook(['0.99'], snapshot_device=snapshot_device, reduction_dtype=reduction_dtype)

        self.manager = HookManager([hook], task=a.task, dataset=a.dataset, model_name=a.model,
                                   run_dir=root / 'research', notebook_protocol=protocol,
                                   schedule_eval_every=a.eval_every if compare else None,
                                   config_path=root / 'config.yaml')

        self.manager.on_train_begin(self.ctx)

    def set_epoch(self):
        super().set_epoch()
        self.ctx.epoch += 1

    def _step_optimizers(self):
        # Only parameters are measured. The parent keeps all AMP/clip/overflow logic.
        c = self.ctx
        c.payload['examples_or_tokens'] = self.last_count
        self.manager.before_optimizer_step(c)

        success = super()._step_optimizers()

        if success:
            c.step += 1
            self.manager.after_optimizer_step(c)
        else:
            self.manager.on_step_skipped(c)

        return success

    def train_step(self, step):
        c = self.ctx
        c.payload['epoch_step'] = step + 1

        loss = super().train_step(step)  # parent updates the original EMAs exactly once

        if self.did_step:
            c.betas['0.99'] = float(self.selected.decay)
            self.manager.after_ema_update(c)

            if self.ramps:
                self.ramps.update(self.model, c.step)

        if step + 1 == len(self):
            if self.ramps and (c.epoch % self.args.eval_every == 0 or c.epoch == self.args.total_epoch):
                scores = self.ramps.evaluate(self, self.test_loader, self.evaluate)
                self.manager.on_schedule_eval(c, **scores)

            self.manager.on_epoch_end(c)

        return loss

    def finish(self):
        report = self.manager.on_train_end(self.ctx)

        if not report['complete']:
            raise RuntimeError(f"Incomplete notebook data: {report['issues']}")

        return report


def run():
    import main as pipeline

    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument('--mqp_schedule_compare', action='store_true')
    parser.add_argument('--mqp_snapshot_device', choices=('model', 'cpu'), default='model')

    options, rest = parser.parse_known_args()
    args = pipeline.parse_args(rest)

    if not args.train or args.resume or args.parallel or int(os.getenv('WORLD_SIZE', '1')) != 1:
        raise ValueError('Use the original entry point outside fresh, single-process training')

    try:
        state = pipeline.init(args)
        trainer = NotebookTrainer(state['trainer'], compare=options.mqp_schedule_compare,
                                  test_loader=state['test_loader'], evaluate=pipeline.evaluate,
                                  snapshot_device=options.mqp_snapshot_device)

        state['trainer'] = trainer
        pipeline.train(args, **state)
        print('Notebook trace:', trainer.finish())
    finally:
        pipeline.dist_util.cleanup_dist()


if __name__ == '__main__':
    run()
