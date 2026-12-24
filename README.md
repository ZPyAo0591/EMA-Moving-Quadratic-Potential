<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Formalization and Numerical Experiments</strong></p>

<p>
  <img src="https://img.shields.io/badge/Python-3776AB?style=flat-square&logo=python&logoColor=white" alt="Python" />
  <img src="https://img.shields.io/badge/PyTorch-EE4C2C?style=flat-square&logo=pytorch&logoColor=white" alt="PyTorch" />
  <img src="https://img.shields.io/badge/Jupyter-F37626?style=flat-square&logo=jupyter&logoColor=white" alt="Jupyter" />
  <img src="https://img.shields.io/badge/Storage-NPZ-013243?style=flat-square&logo=numpy&logoColor=white" alt="NPZ Storage" />
</p>

</div>

## 🧩 Project Organization


| Module | Description |
| :--- | :--- |
| [`main.py`](main.py) | Training entry point. |
| [`experiments/`](experiments/) | Experiment configurations and launcher. |
| [`models/`](models/) | Classification, language, and generation models. |
| [`datasets/`](datasets/) | Dataset loading and preprocessing. |
| [`optimizers/`](optimizers/) | Optimization algorithms. |
| [`tools/`](tools/) | Training and EMA utilities. |
| [`hooks/`](hooks/) | Non-intrusive training statistics. |
| [`evaluations/`](evaluations/) | Checkpoint evaluation and FID reference statistics. |
| [`visualization/`](visualization/) | Numerical analysis and plotting. |


## 🚀 Usage

```bash
pip install -r requirements.txt

# Core experiments (69 runs)
bash run.sh

# Inspect experiment commands
bash run.sh core --dry-run

# Optional experiments
bash run.sh generation_mnist
bash run.sh minimax --one-factor
```

For individual training runs:

```bash
python main.py ...
python -m hooks.notebook ...
```

See the [Training Hooks](hooks/README.md) documentation for statistics collection.

## 📊 Visualization

| Notebook | Description |
| :--- | :--- |
| [`demo_visualization.ipynb`](demo_visualization.ipynb) | Controlled numerical experiments illustrating theoretical results and expected empirical phenomena. |
| [`visualization.ipynb`](visualization.ipynb) | Visualization and analysis of empirical results from neural network training. |

Open either notebook and select **Run All**. The real-results notebook requires completed experiments; it does not launch training or substitute synthetic observations for missing results.

## 📂 Data Format

```text
results/
└── <run_dir>/
    ├── config.yaml
    ├── metrics.csv
    ├── checkpoints/
    └── research/
        └── scalar_trace.npz
```

Run directories are identified by configuration and seed. Timestamps are stored in `config.yaml`. Existing runs are not overwritten.

## 🛠️ Requirements

- Python dependencies listed in [`requirements.txt`](requirements.txt).
- BF16-capable CUDA GPU for formal training experiments.
- FID reference statistics are computed on the first FID-enabled run, or prepared separately:

```bash
python -m evaluations.build_fid_reference --datasets cifar10 mnist
```

Trained checkpoints and precomputed FID statistics are not included.
