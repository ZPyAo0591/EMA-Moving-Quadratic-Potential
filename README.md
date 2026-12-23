# EMA-Moving-Potential
Exponential Moving Average as Gradient Descent on a Moving Quadratic Potential: Lean 4 Formalization and Interactive Visualization

## Training and visualization

```bash
pip install -r requirements.txt
bash run.sh  # optional smoke tests, not the paper training plan
```

- `python main.py ...`: ordinary training.
- `python -m hooks.notebook ...`: training with research statistics.
- `demo_visualization.ipynb`: executed CPU theory experiments; one call per figure block.
- `visualization.ipynb`: staged training, matched real results and checkpoint evaluation.

Both training entry points write to `./results/` by default. Run names use a configuration hash and seed, not a timestamp; the timestamp is stored in `config.yaml`. Existing runs are protected from overwrite.

### FID reference cache

For CIFAR-10 at 32×32, the default is `./reference_batches/fid_stats_cifar_train.npz`.
For MNIST at its native 28×28 resolution, the default is `./reference_batches/fid_stats_mnist_28_train.npz`.
Other datasets/resolutions receive distinct default names. Override with `--ref_batch PATH`.
To precompute both caches without training, run `python build_fid_reference.py --datasets cifar10 mnist`
in the same dependency environment as the training runs.
The first FID-enabled run computes the clean full training-split Inception statistics and saves the exact float64 feature sums, outer-product sums and count. Subsequent runs (including CFG evaluation) restore these statistics. Generated features are always recomputed. The cache records the dataset, resolution, feature protocol and dependency versions; incompatible caches are rejected. External mean/covariance-only NPZ files are not automatically accepted. No precomputed reference data are bundled.

### Notebook interfaces

```python
from visualization import demo
demo.generalization_sweeps()
```

```python
from visualization import pipeline, results
pipeline.configure(stage="baseline", run_training=False)
pipeline.scan()
results.performance()
results.generalization(evaluate=False)
```

Set `run_training=True` deliberately to launch a stage; use `evaluate=True` only when the corresponding final checkpoints exist. `save_stats=True` enables the planned Hook traces and baseline schedule comparison. The research plan retains 69 training runs, including 27 traced runs. The demo uses only CPU controls and never reads real results.

## Final data contract

| Analysis | Data retained | Scope |
|---|---|---|
| Top-1 / PPL / FID trajectories and response curves | `config.yaml`, `metrics.csv` | All planned configurations and EMA decays |
| B.1 tracking, B.2 historical potential, C.1 finite-time spectral tightness | `research/scalar_trace.npz` | 27 designated runs, fixed beta=.99, successful optimizer steps |
| Linear/cosine EMA schedule comparison | Four schedule arrays in the same NPZ | Three LeNet/AdamW baseline seeds; performance, not per-step dynamic-beta spectral traces |
| Generalization-gap decomposition | Final checkpoint (online + every EMA), then `research/generalization.json` | Clean full training/test CE for the four core comparison blocks |
| Conditional generation with CFG | Final checkpoint, FID reference cache, then `cfg_fid_scale2.json` | Six conditional generation runs |
| Empirical optimal memory and improvement points | Optional minimax-stage `config.yaml` and `metrics.csv` | ResNet18/CIFAR-10, seven EMA decays per trajectory |

Keep the original `config.yaml`, `metrics.csv`, final checkpoint, and research NPZ together. The core plan requires all 69 runs (23 configurations × 3 seeds); `save_stats=True` and `schedule_compare=True` must be enabled from the start for the designated traces. The launcher rejects incomplete/duplicate logs, missing final checkpoints when launching, and invalid trace archives. A completed core run does not require retraining for the specified offline CE or CFG evaluations. Use `results.generalization(evaluate=True)` and, in the generation stage, `results.generation(evaluate=True)` to produce the deferred observations. The core audit covers 16 real figure groups, not the optional extension.

## Generation model settings

DiT uses `--patch_size 2` by default (196 tokens for MNIST, 256 for CIFAR-10);
ViT classification retains its existing CLI/plan default of 4. UNet does not
use patches. `unet_28` is a native 28×28 preset with two downsampling steps,
and channel multipliers (1, 2, 2). Input channels are supplied by the dataset configuration (`--in_chans 1` for MNIST).

```bash
python main.py --task generation --dataset mnist --model unet_28 --image_size 28 --in_chans 1 --num_classes 10 --loss mse
python main.py --task generation --dataset mnist --model dit_s --image_size 28 --in_chans 1 --num_classes 10 --patch_size 2 --loss mse
```

For the optional four MNIST configurations (UNet-28 and DiT-S, each
conditional and unconditional, three seeds), use:

```python
pipeline.configure(stage="generation_mnist", run_training=False)
pipeline.scan()
results.performance()
results.generation(evaluate=False)
```

Set `run_training=True` to launch the 12 additional runs. Once the conditional
checkpoints are complete, select the same stage and use
`results.generation(evaluate=True)` for the optional CFG comparison.
MNIST and CIFAR-10 FID panels and reference caches remain separate.
The 69-run core audit excludes this optional stage. Its existing CIFAR-10
DiT configurations now use patch size 2, so previous patch-size-4 DiT logs
do not match the revised plan. To resume an old patch-size-4 checkpoint,
explicitly retain `--patch_size 4` and the original configuration.
`EMA_MNIST_SMOKE=1 bash run.sh` includes the optional MNIST smoke cases.

## Optional empirical optimal-memory extension

The default 69-run protocol is unchanged. The optional `minimax` stage uses ResNet18/CIFAR-10 with batch sizes 16, 32, 64, 128, 256, 512; LR multipliers .1, .3, 1, 3, 10 around .001; and epoch-budget multipliers .25, .5, 1, 2, 4 around 100 epochs. These are design choices, not tuned settings. Each configuration has three seeds and seven EMA decays (.9, .95, .99, .995, .999, .9995, .9999) on one online trajectory. Each horizon is a separate cosine-schedule training run. Start with the 14 unique one-factor configurations (42 runs), or explicitly opt into the full 150 configurations (450 runs).

```python
pipeline.configure(stage="minimax",
                   blocks=("minimax_batch", "minimax_lr", "minimax_horizon"),
                   run_training=False, max_runs=42)
pipeline.scan()
results.minimax()
results.generalization(evaluate=False, include_minimax=True)
```

Set `run_training=True` only after reviewing the selected workload. The full factorial requires removing `blocks` and explicitly raising `max_runs` to 450. The optional plots report test-set grid optima, positive measured gains, in-sample alignment and scaling fits, and a descriptive pointwise envelope. They do not claim held-out hyperparameter selection, a continuous improvement interval, or identification of theoretical drift/variance coefficients. T is a nominal optimizer-step budget computed from batch size and epochs. Fits are omitted if there are too few independent interior optima. Optional clean CE evaluations reuse the same final checkpoints.

## Limits and validation

The ordinary training data are sufficient for the specified real figure interfaces, not every mathematical control in the demo. Conditional update covariance at a fixed state, replace-one coupled trajectories, independent dataset resampling, exact high-order influences, and certified D.87 constants require dedicated experimental protocols. Dataset-size sweeps and dynamic-beta per-step traces are not part of the current real plan. No paper-wide theorem validation is claimed.

The package contains source code and the executed CPU theory notebook, not
trained checkpoints or precomputed FID reference statistics. Real NN
training and FID-50k evaluation must be run in the training environment.
