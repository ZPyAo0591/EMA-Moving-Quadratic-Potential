# Experiment Configurations

| Directory | Experiments |
| :--- | :--- |
| `theory_verification/` | Optimization dynamics, functional approximation, generalization and stability. |
| `scaling_laws/` | Finite-time minimax, N/b/LR/horizon sweeps, EMA ablations and augmentation. |
| `benchmark_eval/` | Vision, flow-matching generation and deferred language benchmarks. |

## YAML Format

```yaml
runner: train
seeds: [0, 1, 2]
base:
  task: classification
  dataset: cifar100
  model: resnet18
  global_batch_size: 128
  lr: 0.1
  total_epoch: 200
  ema_methods: [risk_minimax, regret_minimax]
cases:
  reference: {}
  batch64: {global_batch_size: 64}
  lr_half: {lr: 0.05}
```

- `base`: shared parameters.
- `cases`: named overrides; one-factor sweeps use separate cases.
- `matrix`: independent named axes for intended Cartesian products.
- `seeds`: training or simulation seeds.
- `protocol`: evaluation, hooks, checkpoint and reporting settings.
- `enabled: false`: deferred experiment or unfinished definition.

## Usage

```bash
python main.py --config configs/scaling_laws/cifar_scaling.yaml --list_cases
python main.py --config configs/scaling_laws/cifar_scaling.yaml --case b64/cifar100 --seed 0
torchrun --nproc_per_node=8 main.py --config configs/benchmark_eval/imagenet_resnet50.yaml --case adamw/90/cosine --seed 0
```

`global_batch_size` is the effective batch per optimizer update.
`batch_size` is resolved per rank and per microbatch. Prefix horizons
and EMA methods share the underlying training trajectory.

## Protocols

- Theory/scaling: MNIST 50K training pool + 10K validation; CIFAR 45K
  training pool + 5K validation. Subsets and paired sampling belong to
  the experiment runner, not the standard dataset loader.
- Benchmark: full official training splits; best constant EMA is a
  hindsight oracle selected by mean evaluation accuracy or FID. MultiStep
  schedules use explicit integer epoch milestones (`50/75`, `100/150`,
  `200/300` for CIFAR; `30/60`, `100/200` for ImageNet ResNet-50;
  `50/100`, `100/200` for ImageNet ViT-B/16).
- Constant EMA and Algorithm 1 (`risk_minimax`, `regret_minimax`) share
  the online trajectory with finite-sample calibration and optimizer-step updates.
- Generation: one 400K-step trajectory per model, FID-50K at
  100K/200K/300K/400K. CIFAR-10 U-Net is unconditional with 5K-step warmup
  and constant LR (TorchCFM-referenced training hyperparameters), while
  ImageNet DiT is class-conditional (`CFG=1.0`) with constant LR and no
  warmup; Heun2 uses 50 steps (100 NFE without CFG). ImageNet H5 stores
  mean/std; confirm the VAE checkpoint and latent scaling before training.
- Language: disabled. Exact minimax objective and dynamic baseline
  definitions must be verified before enabling the corresponding cases.
- All training recipes are pilot starting points, not tuned results.

## Execution

`main.py` runs `train`, `replace_one` and `fork` configurations.
Controlled synthetic calculations are available in `demo_visualization.ipynb`.
