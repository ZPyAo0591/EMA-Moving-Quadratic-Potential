# Optimizers

This directory uses native PyTorch optimizers whenever available.
It does not depend on the old `experiments/` directory.

| Name | Implementation |
| --- | --- |
| `sgd` / `sgdm` | `torch.optim.SGD` |
| `adam` | `torch.optim.Adam` |
| `adamw` | `torch.optim.AdamW` |
| `lion` | Google Research's official PyTorch Lion, with source attribution and formatting |
| `muon` | `torch.optim.Muon` for matrices; `ConvMuon` adapter for convolutional weights |
| `signsgd` | Existing SGD pre-hook implementation |

Paper and implementation URLs are included in the Python source headers.
Lion's Apache 2.0 license is included in `LICENSE-Lion.txt`.

## Existing interfaces

```python
from optimizers.optimizer import create_optimizer
from optimizers.scheduler import build_schedulers

optimizers = create_optimizer(args, model)
schedulers = build_schedulers(args, optimizers, steps_per_epoch)
```

Both functions still return lists. All optimizers own the original model
parameters. Do not advance schedulers on an AMP-skipped optimizer step.
Use the LR before the optimizer update as the LR for that EMA update.

SGD accepts `nesterov` (default False for backward compatibility).
Lion uses the official two-beta update and decoupled weight decay.
SignSGD retains the previous coupled-decay convention
`sign(gradient + weight_decay * parameter)`.

## Muon

The PyTorch 2.9.1 class only accepts 2D parameters. `ConvMuon` calls the
same PyTorch functional update on matrices and flattened convolutional
weights, with no local Newton-Schulz implementation. It preserves
parameter identity, shape and gradient references, including
channels-last convolution weights. The functional API is internal in
PyTorch 2.9.1; retain the pinned PyTorch version or re-test when upgrading.

Hidden Linear, ordinary hidden Conv2d and LSTM matrix weights use Muon.
The first convolution, patch/stem embeddings, grouped/depthwise
convolutions, embeddings, classifier/output heads, norms and biases
use AdamW. The full VGG classifier is conservatively assigned to AdamW.
Frozen parameters are excluded, and tied parameters are included once.

The existing YAML fields `momentum`, `nesterov`, `ns_steps`, `eps` and
`muon_adjust_lr_fn` are respected. Default LR adjustment is
`match_rms_adamw`. For Muon, `eps` is the Newton-Schulz epsilon;
`muon_eps` optionally overrides it. Auxiliary AdamW uses `adam_eps`
(default 1e-8). Both optimizers share the same base LR and schedule.

Vision weight decay follows the original recipe. For language models,
embeddings, biases and 1D norm/gain parameters have zero weight decay.
The remaining parameters use the configured weight decay.

## Schedules

`constant`, `cosine`, legacy `step`, `multistep`, and `wsd` are supported
through PyTorch LambdaLR. `total_steps` takes precedence over
`total_tokens` (converted using global_batch_size * bptt), then
`total_epoch * steps_per_epoch`.

Warmup precedence: explicit `warmup_steps` (including zero), then
`warmup_epochs`, then `warmup_fraction`. When integrating the new YAML
parser, use None rather than zero for unspecified `warmup_steps`.
`milestones` are absolute epoch indices; `milestone_fractions` are
converted to epoch indices. WSD uses the final `decay_fraction` of the
step budget and accepts `decay_shape=linear` or `cosine`.
Cosine/WSD reach `final_lr_ratio` on the final optimizer update, unless
the entire budget is warmup. The legacy `final_lr` field also works.

The scheduler does not stop training at the configured budget;
main.py must enforce the step/token/epoch budget. This package does
not edit main.py, trainer.py, EMA, YAML files or evaluations.
The old CLI choices must later include `lion`, `multistep`, and `wsd`.

## Validation

CPU tests on torch 2.10.0 / torchvision 0.25.0 passed:
all six optimizer families, Lion reference recurrence, exact ConvMuon
agreement with native 2D Muon for contiguous and channels-last
weights, disjoint parameter groups, real CIFAR ResNet18/ConvNeXt-T
forward/backward and Muon/AdamW updates, LSTM/GPT parameter grouping,
legacy schedule equivalence, MultiStep/WSD and step/token budgets,
and checkpoint continuation. All 902 expanded training/replace-one
configurations from the available YAML archive constructed their
optimizers and schedules on a toy network.

PyTorch 2.9.1 functional signature was checked against its source,
but this environment does not have that exact version. CUDA, DDP,
AMP and full training runs remain to be tested. Old Muon checkpoints
and old language optimizer checkpoints may be incompatible because
parameter grouping has changed; use fresh runs for the new benchmark.
