from pathlib import Path

import numpy as np
from PIL import Image

from visualization.empirical.data import load_runs, group_runs, mean_curve, methods, best_constant


def decay_grid(runs, metric, split, at=None, **filters):
    result = best_constant(runs, metric, split, at=at, **filters)
    if result is None:
        return None
    best, step, scores = result
    rows = []
    for name in methods(runs, "eval"):
        curve = mean_curve(runs, "eval", metric, method=name, split=split, **filters)
        if curve is None or step not in curve[0]:
            continue
        x, mean, sd, n = curve
        i = np.searchsorted(x, step)
        rows.append(dict(method=name, mean=mean[i], sd=None if sd is None else sd[i], n=n))
    return dict(step=step, best=best, rows=rows)


def load_samples(run, step=None, methods=None):
    folder = Path(run) / "samples"
    paths = sorted(folder.glob("step_*.png"))
    if step is None and paths:
        step = max(int(p.stem.split("_")[1]) for p in paths)
    result = {}
    for path in paths:
        _, index, name = path.stem.split("_", 2)
        if int(index) == step and (methods is None or name in methods):
            with Image.open(path) as image:
                result[name] = np.array(image.convert("RGB"))
    if not result:
        print(f"No samples: {folder}")
    return result
