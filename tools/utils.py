import argparse
import csv
import json
import os
import random
import shutil
from copy import copy
from datetime import datetime
from pathlib import Path
from tempfile import NamedTemporaryFile

import numpy as np
import torch
import torch.distributed as dist

from . import dist_util


def str2bool(value):
    if isinstance(value, bool):
        return value
    if isinstance(value, str):
        value = value.strip().lower()
        if value in ("yes", "true", "t", "y", "1"):
            return True
        if value in ("no", "false", "f", "n", "0"):
            return False
    raise argparse.ArgumentTypeError("Boolean value expected.")


def snapshot_python_sources(args, project_root=None):
    root = Path(project_root or Path(__file__).resolve().parents[1]).resolve()
    logdir = Path(args.logdir).resolve()
    destination = logdir / "code"

    excluded = logdir
    if logdir.parent != root and logdir.parent.is_relative_to(root):
        excluded = logdir.parent

    for folder, dirs, files in os.walk(root):
        folder = Path(folder)
        dirs[:] = [
            name for name in dirs
            if not name.startswith(".")
            and name not in ("__pycache__", "venv", "site-packages")
            and not (folder / name).is_relative_to(excluded)
        ]
        for name in files:
            source = folder / name
            if source.suffix not in (".py", ".cpp", ".cu") or source.is_symlink():
                continue
            target = destination / source.relative_to(root)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
    return destination


def generate_logdir(args, logdir=None, *, config=None):
    import yaml

    if logdir is None:
        timestamp = datetime.now().strftime("%Y%m%d-%H%M%S-%f")
        logdir = Path(args.logdir or "runs") / timestamp

    logdir = Path(logdir).resolve()
    args.logdir = str(logdir)
    if not dist_util.is_main_process():
        return logdir

    logdir.mkdir(parents=True, exist_ok=True)
    if any(logdir.iterdir()):
        raise ValueError(f"Run directory is not empty: {logdir}")

    config = vars(args) if config is None else config
    contents = json.dumps(config, indent=2, default=str)
    (logdir / "config.json").write_text(contents + "\n", encoding="utf-8")
    with (logdir / "config.yaml").open("w", encoding="utf-8") as stream:
        yaml.safe_dump(json.loads(contents), stream, sort_keys=False)

    snapshot_python_sources(args)
    return logdir


def set_random_seed(args, seed):
    rank = dist.get_rank() if args.parallel else 0
    seed = seed + rank
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)
    torch.cuda.manual_seed(seed)
    torch.cuda.manual_seed_all(seed)

    torch.backends.cudnn.deterministic = True
    torch.backends.cudnn.benchmark = False
    return seed


def unwrap_model(model):
    wrappers = (torch.nn.DataParallel, torch.nn.parallel.DistributedDataParallel)
    return model.module if isinstance(model, wrappers) else model


def load_model_weights(model, weights):
    model = unwrap_model(model)
    checkpoint_uses_prefix = weights and all(name.startswith("module.") for name in weights)
    if checkpoint_uses_prefix and not all(name.startswith("module.") for name in model.state_dict()):
        weights = copy(weights)
        torch.nn.modules.utils.consume_prefix_in_state_dict_if_present(weights, "module.")
    model.load_state_dict(weights)


def save_checkpoint(path, state):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)

    with NamedTemporaryFile(dir=path.parent, suffix=".tmp", delete=False) as file:
        temp = Path(file.name)
    try:
        torch.save(state, temp)
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


def load_checkpoint(path, model=None, optimizer=None):
    state = torch.load(path, map_location="cpu", weights_only=True)

    if model is not None:
        load_model_weights(model, state["model"])
    if optimizer is not None:
        if "optimizer" in state:
            optimizer_state = state["optimizer"]
        else:
            optimizer_state, = state["optimizers"]
        optimizer.load_state_dict(optimizer_state)
    return state


def write_metrics(path, rows):
    fields = (
        "epoch", "step", "split", "loss", "top1", "perplexity",
        "count", "lr", "lr_last", "adamw_lr", "adamw_lr_last", "fid",
    )
    temp = path.with_suffix(".tmp")
    with temp.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)
    temp.replace(path)


def save_samples(args, predictors, image_shape, epoch, device, logdir, *, num_classes=None):
    if not dist_util.is_main_process():
        return

    from torchvision.utils import save_image

    from .flow_matching import FlowMatching

    solver = getattr(args, "solver", None) or getattr(args, "sample_solver", "euler")
    num_steps = 2 if solver == "dopri5" else args.sample_steps + 1
    flow = FlowMatching()
    generator = torch.Generator(device=device).manual_seed(args.seed + 2)
    noise = torch.randn((args.sample_size, *image_shape), device=device, generator=generator)
    model_kwargs = {}
    if num_classes is not None:
        model_kwargs["y"] = torch.randint(num_classes, (args.sample_size,), device=device, generator=generator)
    folder = Path(logdir) / "samples"
    folder.mkdir(exist_ok=True)

    for label, decay, model in predictors:
        name = label if decay is None else f"{label}_{decay:g}"
        was_training = model.training
        model.eval()
        try:
            samples = flow.sample(model, noise, device, num_steps=num_steps, solver=solver, **model_kwargs)
        finally:
            model.train(was_training)

        images = samples.clamp(-1, 1).add(1).mul(0.5)
        path = folder / f"epoch_{epoch:04d}_{name}.png"
        save_image(images, path, nrow=min(8, args.sample_size))
