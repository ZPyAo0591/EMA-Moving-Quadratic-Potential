
<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Training Hooks</strong></p>

<p>
  <img src="https://img.shields.io/badge/Python-3776AB?style=flat-square&logo=python&logoColor=white" alt="Python" />
  <img src="https://img.shields.io/badge/PyTorch-EE4C2C?style=flat-square&logo=pytorch&logoColor=white" alt="PyTorch" />
  <img src="https://img.shields.io/badge/Storage-NPZ-013243?style=flat-square&logo=numpy&logoColor=white" alt="NPZ Storage" />
  <img src="https://img.shields.io/badge/Integration-Non--intrusive-brightgreen?style=flat-square" alt="Non-intrusive Integration" />
</p>

</div>

## 🧩 Module Organization

| File | Description |
| :--- | :--- |
| [`base.py`](base.py) | Base hook and training context. |
| [`manager.py`](manager.py) | Hook lifecycle, coordination, and validation. |
| [`memory.py`](memory.py) | EMA tracking, potential, spectral, and memory statistics. |
| [`storage.py`](storage.py) | NPZ storage and data access. |
| [`notebook.py`](notebook.py) | Training launcher and dynamic EMA schedule comparison. |
| [`__init__.py`](__init__.py) | Public API. |

## 🚀 Usage

Run from the project root with the original training arguments:

```bash
# Standard training
python main.py ...

# Training with statistics
python -m hooks.notebook ...

# Training with linear and cosine EMA comparison
python -m hooks.notebook --mqp_schedule_compare ...
```

- The statistics launcher requires `--ema_decay` to include `0.99`.
- Schedule comparison is intended for the LeNet/MNIST/AdamW baseline.
- Use `--mqp_snapshot_device cpu` to reduce GPU snapshot memory.

`visualization.ipynb` uses the `visualization/` package to select the training entry point and load the resulting statistics.

## 📂 Data Format

```text
<run_dir>/
├── config.yaml
├── metrics.csv
├── checkpoints/
└── research/
    └── scalar_trace.npz
```

| Group | NPZ Keys |
| :--- | :--- |
| **Index** | `step`, `epoch`, `epoch_step`, `examples_or_tokens`, `ema_id`, `beta` |
| **Update and Tracking** | `update_norm`, `update_sq`, `lag_norm`, `lag_sq`, `pre_lag_sq` |
| **Potential and Spectrum** | `historical`, `covariance_trace`, `moving_pre`, `moving_post`, `bound`, `recurrence_residual`, `spectral_energy` |
| **Memory** | `mean_age`, `weight_sq_mass`, `ess`, `initial_retention` |
| **Schedule (Optional)** | `schedule_epoch`, `schedule_step`, `schedule_linear_top1`, `schedule_cosine_top1` |
| **Metadata** | `meta_json` |

The archive contains 23 keys (27 with schedule comparison). Scalar statistics are recorded per successful optimizer update for EMA 0.99 by default. Schedule metrics are recorded per evaluation epoch. Floating-point step statistics are stored as `float64`.

```python
from hooks import load_notebook_data, validate_notebook_trace

run = "path/to/run_dir"

print(validate_notebook_trace(run))

trace, ramps, metadata = load_notebook_data(run)
```

## 🛠️ Requirements

- Original project dependencies; BF16-capable CUDA GPU for the formal experiments.
- Single-process training from scratch for the statistics launcher.
- Complete traces without skipped optimizer updates for notebook validation.
- One writer per run directory.

Archives are saved atomically every 4096 rows and at epoch boundaries. The launcher does not support checkpoint resumption.

Run directories are named by dataset, model, optimizer, seed, and a short configuration hash. The creation timestamp is stored only in `config.yaml`. Existing runs are never overwritten.
