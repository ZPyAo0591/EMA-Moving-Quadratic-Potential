"""Reusable real-image FID statistics for the repository's fixed Inception protocol."""
import json
import os
import tempfile
from importlib.metadata import version
from pathlib import Path

import numpy as np
import torch


def default_ref_batch(dataset, image_size):
    if dataset == "cifar10" and image_size == 32:
        return "./reference_batches/fid_stats_cifar_train.npz"
    return f"./reference_batches/fid_stats_{dataset}_{image_size}_train.npz"


def reference_protocol(dataset, image_size, count):
    return dict(
        format_version=1, dataset=dataset, split="train", image_size=image_size,
        count=count, feature=2048, extractor="torch-fidelity inception-v3",
        input="RGB uint8, unaugmented, grayscale replicated",
        antialias=False, normalize=False,
        versions={name: version(name) for name in
                  ("torch", "torchvision", "torchmetrics", "torch-fidelity")},
    )


@torch.no_grad()
def load_reference(metric, path, protocol):
    """Restore TorchMetrics' exact float64 sufficient statistics."""
    path = Path(path)
    if not path.is_file():
        return False
    with np.load(path, allow_pickle=False) as data:
        required = {"meta_json", "feature_sum", "feature_outer_sum", "count"}
        if not required.issubset(data.files):
            raise ValueError(f"Unsupported FID cache format: {path}. Use a new --ref_batch path to build repository-compatible statistics.")
        stored_meta = json.loads(data["meta_json"].item())
        if (not isinstance(stored_meta, dict)
                or {k: v for k, v in stored_meta.items() if k != "versions"}
                != {k: v for k, v in protocol.items() if k != "versions"}):
            raise ValueError(f"FID reference protocol mismatch: {path}. Choose a new --ref_batch or remove the stale cache.")
        total = data["feature_sum"]
        outer = data["feature_outer_sum"]
        count = data["count"]
        dim = protocol["feature"]
        if (total.shape != (dim,) or outer.shape != (dim, dim)
                or total.dtype != np.float64 or outer.dtype != np.float64
                or count.shape != () or count.dtype.kind not in "iu"
                or int(count) != protocol["count"] or int(count) < 2
                or not np.isfinite(total).all() or not np.isfinite(outer).all()
                or not np.allclose(outer, outer.T, rtol=1e-10, atol=1e-8)
                or np.any(np.diag(outer) < 0)):
            raise ValueError(f"Invalid FID reference statistics: {path}")
        metric.real_features_sum.copy_(torch.from_numpy(total))
        metric.real_features_cov_sum.copy_(torch.from_numpy(outer))
        metric.real_features_num_samples.fill_(int(count))
    return True


@torch.no_grad()
def save_reference(metric, path, protocol):
    path = Path(path)
    count = int(metric.real_features_num_samples.item())
    if count != protocol["count"] or count < 2:
        raise ValueError("Incomplete FID reference dataset")
    total = metric.real_features_sum.detach().cpu().numpy()
    outer = metric.real_features_cov_sum.detach().cpu().numpy()
    if not np.isfinite(total).all() or not np.isfinite(outer).all():
        raise ValueError("Nonfinite FID reference statistics")
    path.parent.mkdir(parents=True, exist_ok=True)
    # Write to a unique temporary file; publish only a complete NPZ.
    fd, tmp = tempfile.mkstemp(dir=path.parent, suffix=".npz")
    try:
        with os.fdopen(fd, "wb") as stream:
            np.savez_compressed(stream, feature_sum=total, feature_outer_sum=outer,
                                count=np.int64(count), meta_json=json.dumps(protocol, sort_keys=True))
        # Another process may have published the same cache in the meantime.
        # Validate and reuse it rather than overwrite an incompatible cache.
        try:
            os.link(tmp, path)
        except FileExistsError:
            load_reference(metric, path, protocol)
    finally:
        Path(tmp).unlink(missing_ok=True)
