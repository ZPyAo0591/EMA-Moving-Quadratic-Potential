<div align="center">

<h1>Exponential Moving Average:<br/>Gradient Descent on Moving Quadratic Potentials</h1>

<p><em>Formalization and Numerical Experiments</em></p>

<p>
  <img src="https://img.shields.io/badge/Python-3776AB?style=flat-square&logo=python&logoColor=white" alt="Python" />
  <img src="https://img.shields.io/badge/PyTorch-EE4C2C?style=flat-square&logo=pytorch&logoColor=white" alt="PyTorch" />
  <img src="https://img.shields.io/badge/Jupyter-F37626?style=flat-square&logo=jupyter&logoColor=white" alt="Jupyter" />
  <img src="https://img.shields.io/badge/Storage-NPZ-013243?style=flat-square&logo=numpy&logoColor=white" alt="NPZ Storage" />
</p>

<p>
  <a href="#organization">Project Organization</a> &nbsp;·&nbsp;
  <a href="#usage">Usage</a> &nbsp;·&nbsp;
  <a href="#visualization">Visualization</a> &nbsp;·&nbsp;
  <a href="#requirements">Requirements</a>
</p>

</div>

<br/>

<a id="organization"></a>
## 🗂️ Project Organization

<table>
  <thead>
    <tr>
      <th align="left">Training &amp; Models</th>
      <th align="left">Diagnostics, Evaluation &amp; Plotting</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td valign="top">
        • <a href="main.py"><code>main.py</code></a> — Training and evaluation entry point.<br/>
        • <a href="configs/"><code>configs/</code></a> — YAML experiment configurations.<br/>
        • <a href="models/"><code>models/</code></a> — Classification, language, and generation models.<br/>
        • <a href="datasets/"><code>datasets/</code></a> — Data loading, preprocessing, and sampling.<br/>
        • <a href="optimizers/"><code>optimizers/</code></a> — Optimizers and parameter groups.
      </td>
      <td valign="top">
        • <a href="tools/"><code>tools/</code></a> — Training, EMA, flow matching, and logging.<br/>
        • <a href="hooks/"><code>hooks/</code></a> — Optional training diagnostics.<br/>
        • <a href="evaluations/"><code>evaluations/</code></a> — Metrics and FID reference statistics.<br/>
        • <a href="demo/"><code>demo/</code></a> — Controlled simulations and analytic calculations.<br/>
        • <a href="visualization/"><code>visualization/</code></a> — Measured-data analysis and plotting.
      </td>
    </tr>
  </tbody>
</table>

<br/>

<a id="usage"></a>
## ⚡ Usage

Run commands from `experiment/`.

```bash
pip install -r requirements.txt

# List experiment cases.
python main.py --config configs/scaling_laws/cifar_scaling.yaml --list_cases

# Run one case and seed.
python main.py --config configs/scaling_laws/cifar_scaling.yaml --case reference/cifar100 --seed 0

# Run a benchmark.
python main.py --config configs/benchmark_eval/cifar_resnet34.yaml --case adamw/cifar100/200/cosine --seed 0
```

> **Tip:** `python main.py --help` lists all options. Explicit command-line options override YAML values; omit `--case` or `--seed` to run all corresponding configured cases or seeds.

### Grouped Runs

`run.sh` wraps `main.py` for grouped benchmark parts, fine-grained targets, and single config short names. Set `NPROC` (>1) to launch with `torchrun --nproc_per_node="${NPROC}" main.py --parallel true`, and append extra flags to forward them to `main.py`. Passing no arguments or a flag starting with `-` forwards directly to `python main.py`.

```bash
# Main parts: cifar, imagenet, generation, nlp
./run.sh cifar
NPROC=32 ./run.sh imagenet --data_dir ./data

# Fine-grained targets: gen_cifar, gen_imagenet, nlp_wiki, nlp_large, theory
./run.sh nlp_wiki
./run.sh nlp_large --seed 0
./run.sh gen_cifar

# Single benchmark config short name (maps to configs/benchmark_eval/<name>.yaml)
./run.sh cifar_resnet34 --seed 0
```

### EMA and Hooks

```bash
python main.py --config configs/scaling_laws/cifar_scaling.yaml --case reference/cifar100 --seed 0 \
  --ema_decay 0.99 0.999 --ema_methods risk_minimax regret_minimax \
  --hook true --hooks tracking potential spectrum
```

All EMA models share the same online trajectory. `risk_minimax` and `regret_minimax` denote the two Algorithm 1 minimax schedules (the shorthand alias `ours` enables both). Use `--hook false` to disable diagnostics, or `--spectrum false` to disable spectral analysis independently.

### Trainium Precompilation

Before long runs on AWS Trainium (`--device xla`, default on this branch), warm up the Neuron compile cache for unique graph shapes in isolated subprocesses:

```bash
# Preview unique precompilation jobs across all enabled configs.
python precompile_trainium.py --dry_run

# Precompile all enabled configs (or a specific config / case).
python precompile_trainium.py
python precompile_trainium.py --config configs/benchmark_eval/cifar_resnet34.yaml --case adamw/cifar100/200/cosine
```

Use `--nproc_per_node` for multi-worker distributed runs and `--use_parallel_compile` to wrap invocations with `neuron_parallel_compile`.

### Run Directory

```text
log/
└── scaling_laws/cifar_scaling/reference/cifar100/seed_000/
    ├── config.yaml
    ├── data/
    │   └── results.npz
    └── checkpoints.pth
```

Generation previews are written to `samples/` only when `--sample_freq` is positive. Figures are displayed in Jupyter and exported manually.

```python
import numpy as np
import torch

with np.load("log/scaling_laws/cifar_scaling/reference/cifar100/seed_000/data/results.npz", allow_pickle=False) as data:
    step = data["train__step"]
    loss = data["train__loss"]

ckpt = torch.load(
    "log/scaling_laws/cifar_scaling/reference/cifar100/seed_000/checkpoints.pth",
    map_location="cpu",
    weights_only=True,
)
print(ckpt.keys())
weights = ckpt["last"]["ema"]["risk_minimax"]["model"]
```

The NPZ contains scalar measurements. The checkpoint contains model weights and training states, including optimizer, scheduler, RNG, and hook states. Save intervals are controlled by `checkpoint_steps`, `checkpoint_epochs`, `save_every`, and `save_best`.

### Resume and Evaluation

```bash
python main.py --resume log/scaling_laws/cifar_scaling/reference/cifar100/seed_000/checkpoints.pth
python main.py --resume log/scaling_laws/cifar_scaling/reference/cifar100/seed_000/checkpoints.pth --checkpoint_key epoch_0100
python main.py --resume log/scaling_laws/cifar_scaling/reference/cifar100/seed_000/checkpoints.pth --train false
```

> **Note:** Resuming an earlier state truncates subsequent training records when training continues. A checkpoint archive is rewritten at each save; limit retained snapshots for large models.

<br/>

<a id="visualization"></a>
## 📊 Visualization

| Notebook | Description |
| :--- | :--- |
| [`demo_visualization.ipynb`](demo_visualization.ipynb) | Six paper figure previews and additional controlled experiments (CPU). |
| [`visualization.ipynb`](visualization.ipynb) | Measured results for Appendices G and H. |

```text
demo/
├── data.py             # Paper figure controls
└── theory.py           # Additional analytic controls
visualization/
├── style.py
├── theory/
│   └── plots.py
├── empirical/
│   ├── data.py
│   └── plots.py
└── benchmark/
    ├── data.py
    └── plots.py
```

Open the notebooks from the project directory. Each figure group has a description, a data call, and a plotting call. Edit paths and filters in the data call; edit `figsize`, `style`, or other plot arguments in the plotting call.

```python
from visualization.empirical import data, plots

runs = data.load_runs("log/theory_verification/mnist_diagnostics", model="mlp")
figures = plots.plot_dynamics(runs, style={"font_size": 9, "line_width": 1.5})
```

To export a displayed figure, call `figures[0].savefig("dynamics.pdf", bbox_inches="tight")`.

```python
from demo import data
from visualization.empirical import plots

observations = data.figure5()
fig = plots.plot_figure(observations, figsize=(15, 7))
fig.savefig("scaling_demo.pdf", bbox_inches="tight")
```

> **Notes on Measured vs. Demo Notebooks:**
> - **Measured (`visualization.ipynb`)**: Requires completed experiments and does not substitute synthetic data for missing observations. Figure G5 reads validation NLL (`eval__loss`), `effective_N`, `global_batch_size`, and the recorded fork `protocol.lr_ratio`. Reference scaling and dynamic baselines are not generated when disabled in the configuration.
> - **Demo (`demo_visualization.ipynb`)**: Includes cached figure outputs. Its G1–G6 panels are controlled previews, not neural-network results, and the original analytic groups follow the paper figure previews. The normalized minimax control does not implement the full relaxed-optimum comparison. Measured G1–G3 panels retain the available hook interfaces; G4 is currently a demo-only group.

<br/>

<a id="requirements"></a>
## 📦 Requirements

- See [`requirements.txt`](requirements.txt).
- GPU training requires a compatible PyTorch/CUDA installation.
- ImageNet latent decoding requires the VAE used by the latent encoder.
- Language configurations are disabled until tokenized datasets are prepared.
- FID reference statistics are computed or loaded on FID-enabled runs.