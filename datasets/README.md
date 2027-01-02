<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Datasets and Data Augmentation</strong></p>

</div>

## Module Organization

| File | Description |
| :--- | :--- |
| [`data_loader.py`](data_loader.py) | Unified dataset and evaluation loader. |
| [`vision.py`](vision.py) | `VisionData`, `Latent` and `ReferenceImages`. |
| [`augmentation.py`](augmentation.py) | Image preprocessing and data augmentation. |
| [`language.py`](language.py) | Word-level and pretokenized language corpora. |
| [`synthetic.py`](synthetic.py) | Finite-sample quadratic datasets and sampling. |

## Datasets

| Dataset | Task | Format |
| :--- | :--- | :--- |
| `mnist` | Classification | Torchvision |
| `cifar10`, `cifar100` | Classification / Generation | Torchvision |
| `imagenet` | Classification / Generation | ImageFolder (`train/`, `val/`), Hugging Face Arrow (`save_to_disk`), or Hugging Face Parquet (`train-*.parquet`, `validation-*.parquet`) |
| `imagenet_latent` | Generation | H5 VAE mean and std (`train_latents`, `train_labels`; optional `val_*`, `test_*`) |
| `ptb`, `wikitext2`, `wikitext103` | Language | Word-level text |
| `openwebtext`, `fineweb_edu` | Language | Local token files |

## Data Augmentation

| Policy | Classification | Pixel Generation |
| :--- | :--- | :--- |
| `none` | Deterministic preprocessing | Deterministic preprocessing |
| `standard` | CIFAR crop + flip; ImageNet resized crop + flip | Horizontal flip |
| `cutout` | Standard + Cutout | |
| `autoaugment` | Standard + AutoAugment | |
| `randaugment` | Standard + RandAugment | |
| `trivialaugment` | Standard + TrivialAugmentWide | |
| `augmix` | Standard + AugMix | |

MNIST supports `none`, `standard` and `cutout` (no default crop or flip).
H5 latents use `none` and return the stored VAE mean and std without sampling or scaling.

| Parameter | Default |
| :--- | :--- |
| `crop_padding` | 4 |
| `crop_scale` | [0.08, 1.0] |
| `horizontal_flip` | 0.5 (RGB) |
| `interpolation` | bilinear |
| `cutout_length`, `cutout_holes` | half the input size, 1 |
| `autoaugment_policy` | cifar10 / imagenet |
| `randaugment_n`, `randaugment_m` | 2, 9 |
| `augmix_severity` | 3 |
| `color_jitter`, `rotation`, `random_erasing` | 0 |

Optional image augmentations apply only to non-`none` classification policies.
AugMix uses bilinear affine interpolation when bicubic resize is selected.
Mixup, CutMix and label smoothing belong to the training and loss modules.

## Usage

```python
from datasets.data_loader import load_dataset, build_eval_loader

train, val, test, probe, channels, size, classes = load_dataset(args, device)
loader, channels, size, classes = build_eval_loader(args, "train", device)
```

```python
from datasets.vision import VisionData

data = VisionData(args)
train, val, test, probe, channels, size, classes = data.build_loaders(device)
loader, channels, size, classes = data.build_eval_loader("train", device)
```

Evaluation splits use deterministic transforms. For `imagenet`, the loader
auto-detects ImageFolder (`train/`, `val/`), Hugging Face Arrow
(`dataset_dict.json` or `train/`/`validation/` with `dataset_info.json` under
`data_dir` or `data_dir/imagenet`), and Hugging Face Parquet
(`train-*.parquet`, `validation-*.parquet` under `data_dir`, `data_dir/data`,
`data_dir/imagenet`, or `data_dir/imagenet/data`). The `validation` (or `val`)
split is exposed as the test split, and Hugging Face images are always
converted to RGB before applying transforms. For H5 latents, set `data_dir` to
the H5 file or use `latent_path`. RGB FID references use
`ReferenceImages("imagenet", rgb_data_dir, "train", image_size=256)`.

## ImageNet Latents

The H5 datasets store concatenated VAE mean and standard deviation in
`[N, 2*C, H, W]` format. The loader returns the original posterior tensor
and class label, while `channels` reports the sampled latent channels `C`.
For a 256×256 image with a four-channel VAE and 8× downsampling, the
stored tensor is `[8, 32, 32]` and the model input is `[4, 32, 32]`.
Posterior sampling and `latent_scale` are handled by the trainer.

Pretokenized corpora use `data_dir/<dataset>/` or `token_dir`, with
`meta.json` (e.g. `{"vocab_size": 50257, "dtype": "uint16"}`) and
`train`, `val`, `test` files in `.bin` or `.npy` format. Use
`language_format="tokens"` for pretokenized WikiText.

## Synthetic Data

```python
import numpy as np
from datasets.synthetic import BoundedQuadratic, batch_indices, quadratic_gradient

data = BoundedQuadratic(N=4096, dimension=5, seed=2026)
neighbor = data.replace_one(index=0, seed=2027)
rng = np.random.default_rng(0)
w = np.zeros(data.dimension)

for indices in batch_indices(len(data), 64, rng, sampling="rr"):
    w -= 0.05 * quadratic_gradient(w, data[indices])

risk = data.population_risk(w)
gap = data.generalization_gap(w)
```

Supports independent dataset generation, RR/WR sampling, shared sample
indices, replace-one datasets, exact empirical/population risk and bounded
loss on the parameter box.
