import argparse
import csv
import hashlib
import math
import random
from datetime import datetime
from pathlib import Path

import numpy as np
import torch
import torch.distributed as dist
import yaml

from . import dist_util


def str2bool(v):
    if isinstance(v, bool):
        return v
    if v.lower() in ("yes", "true", "t", "y", "1"):
        return True
    if v.lower() in ("no", "false", "f", "n", "0"):
        return False
    raise argparse.ArgumentTypeError("Boolean value expected.")


def save_config(args, *, precision=None):
    path = Path(args.logdir) / "config.yaml"
    config = dict(vars(args))
    if precision is not None:
        config["precision"] = precision
    if path.is_file():
        previous = yaml.safe_load(path.read_text(encoding="utf-8")) or {}
        if "timestamp" in previous:
            config["timestamp"] = previous["timestamp"]
    else:
        config["timestamp"] = datetime.now().astimezone().isoformat(timespec="seconds")
    with path.open("w", encoding="utf-8") as f:
        yaml.safe_dump(config, f, sort_keys=False)


def generate_logdir(args):
    logdir, error = None, None
    if dist_util.is_main_process():
        config = {k: v for k, v in vars(args).items()
                  if k not in {"logdir", "resume", "timestamp"}}
        digest = hashlib.sha256(yaml.safe_dump(config, sort_keys=True).encode("utf-8")).hexdigest()[:12]
        name = f"{args.dataset}_{args.model}_{args.optim}_seed{args.seed}_{digest}"
        folder = Path(args.logdir) / args.task / name
        try:
            folder.mkdir(parents=True, exist_ok=False)
        except FileExistsError:
            error = f"Run directory already exists: {folder.resolve()}. Use --resume, a different --logdir, or remove the old run explicitly."
        else:
            logdir = str(folder.resolve())
            args.logdir = logdir
            save_config(args)
    if args.parallel:
        result = [logdir, error]
        dist.broadcast_object_list(result, src=0)
        logdir, error = result
    if error is not None:
        raise FileExistsError(error)
    args.logdir = logdir
    return Path(logdir)


def set_random_seed(args, seed):
    rank = dist.get_rank() if args.parallel else 0
    seed = seed + rank

    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)

    torch.backends.cudnn.deterministic = True
    torch.backends.cudnn.benchmark = False


def capture_rng(device, loader):
    generator = getattr(loader, "generator", None)
    name, keys, position, has_gauss, gaussian = np.random.get_state()

    # Store NumPy keys as a list for torch.load(weights_only=True).
    return {
        "python": random.getstate(),
        "numpy": (name, keys.tolist(), position, has_gauss, gaussian),
        "torch": torch.get_rng_state(),
        "cuda": torch.cuda.get_rng_state(device) if device.type == "cuda" else None,
        "loader": generator.get_state() if generator is not None else None,
    }


def restore_rng(state, device, loader):
    random.setstate(state["python"])
    name, keys, position, has_gauss, gaussian = state["numpy"]
    np.random.set_state((name, np.asarray(keys, dtype=np.uint32), position, has_gauss, gaussian))
    torch.set_rng_state(state["torch"])

    if device.type == "cuda" and state["cuda"] is not None:
        torch.cuda.set_rng_state(state["cuda"], device)

    generator = getattr(loader, "generator", None)
    if generator is not None and state["loader"] is not None:
        generator.set_state(state["loader"])


def unwrap_model(model):
    if isinstance(model, torch.nn.parallel.DistributedDataParallel):
        return model.module
    return model


def save_checkpoint(args, epoch, state, name=None):
    if dist_util.is_main_process():
        checkpoint_dir = Path(args.logdir) / "checkpoints"
        checkpoint_dir.mkdir(parents=True, exist_ok=True)
        filename = name or f"{args.task}_{args.model}_{args.dataset}_{epoch}.pth"
        path = checkpoint_dir / filename
        torch.save(state, path)
        print(f"Checkpoint saved: {path}")


def load_checkpoint(path):
    checkpoint = torch.load(path, map_location="cpu", weights_only=True)
    if dist_util.is_main_process():
        print(f"Checkpoint loaded: {path}")
    return checkpoint


def metrics_row(task, epoch, train_loss=None, ema_decays=()):
    row = dict(epoch=epoch, train_loss=train_loss)
    if task == "generation":
        row["metric (fid)"] = None
        for decay in ema_decays:
            row[f"metric (fid)_ema_{decay}"] = None
    else:
        if task == "language":
            row["val_loss"] = None
        row["test_loss"] = None
        metric = "top1" if task == "classification" else "perplexity"
        splits = ("test", "val") if task == "language" else ("test",)
        row.update({f"{split}_metric ({metric})": None for split in ("train", *splits)})
        for decay in ema_decays:
            row.update({f"{split}_metric ({metric})_ema_{decay}": None for split in splits})
    return row


def update_metrics(row, split, metrics, decay=None):
    prefix = f"{split}_" if split is not None else ""
    suffix = "" if decay is None else f"_ema_{decay}"
    for key, value in metrics.items():
        if key == "loss":
            if decay is None:
                row[f"{prefix}loss"] = value
        else:
            row[f"{prefix}metric ({key}){suffix}"] = value


def read_metrics(path):
    if not Path(path).exists():
        return []
    with open(path, "r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def write_metrics(path, rows):
    if not dist_util.is_main_process() or not rows:
        return
    with open(path, "w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)


def eval_metrics(args, row, evaluate, val=False, test=False, fid=False, **kwargs):
    for _, decay, predictor in kwargs["predictors"]:
        if fid:
            update_metrics(row, None, evaluate(args, predictor, fid=True, **kwargs), decay)
        else:
            for split, enabled in (("val", val), ("test", test)):
                loader = kwargs[f"{split}_loader"]
                if enabled and loader is not None:
                    update_metrics(row, split, evaluate(args, predictor, loader=loader, **kwargs), decay)

@torch.no_grad()
def save_samples(args, predictors, image_shape, epoch, device, logdir, *, num_classes=None):
    if not dist_util.is_main_process():
        return

    from torchvision.utils import save_image
    from .flow_matching import FlowMatching

    flow = FlowMatching()

    # Use the same noise and labels at each epoch without changing training RNG.
    generator = torch.Generator(device=device).manual_seed(args.seed)
    noise = torch.randn((args.sample_size, *image_shape), device=device, generator=generator)
    model_kwargs = {}
    if num_classes is not None:
        model_kwargs["y"] = torch.randint(
            num_classes, (args.sample_size,), device=device, generator=generator
        )

    folder = Path(logdir) / "samples"
    folder.mkdir(exist_ok=True)

    for label, decay, model in predictors:
        model = unwrap_model(model)
        name = label if decay is None else f"{label}_{decay}"
        was_training = model.training
        model.eval()
        try:
            samples = flow.sample(
                model, noise, device, num_steps=args.sample_steps,
                solver=args.solver, **model_kwargs
            )
        finally:
            model.train(was_training)

        # Convert training image range [-1, 1] to [0, 1].
        images = (samples + 1) / 2
        save_image(images, folder / f"epoch_{epoch:04d}_{name}.png")

def resume_training(args, **kwargs):
    checkpoint = kwargs["checkpoint"]
    if checkpoint is None:
        return 1, [], {}

    start_epoch = checkpoint["epoch"] + 1
    rank = dist.get_rank() if args.parallel else 0
    restore_rng(checkpoint["rng_states"][rank], kwargs["device"], kwargs["train_loader"])

    rows = []
    if dist_util.is_main_process():
        rows = [row for row in read_metrics(Path(args.logdir) / "metrics.csv")
                if int(row["epoch"]) < start_epoch]
        assert all(row.keys() == metrics_row(args.task, 0, ema_decays=args.ema_decay).keys()
                   for row in rows), "CSV columns do not match the current experiment"

    return start_epoch, rows, checkpoint.get("best_metrics", {}).copy()


def update_best_metrics(args, row, best_metrics, predictors):
    if not args.eval or not args.save_best or args.task == "generation":
        return []

    classification = args.task == "classification"
    metric = "test_metric (top1)" if classification else "val_metric (perplexity)"
    names = []

    for label, decay, _ in predictors:
        name = label if decay is None else f"{label}_{decay}"
        key = metric if decay is None else f"{metric}_ema_{decay}"
        score = row.get(key)
        previous = best_metrics.get(name, -math.inf if classification else math.inf)
        if score is not None and math.isfinite(score) and (score > previous if classification else score < previous):
            best_metrics[name] = score
            names.append(f"best_{name}.pth")

    return names


def save_checkpoints(args, epoch, periodic, best_names, best_metrics, **kwargs):
    save = periodic or bool(best_names)

    # Rank zero decides whether a best-only checkpoint is needed.
    if args.parallel and not periodic and args.eval and args.save_best and args.task != "generation":
        flags = [save]
        dist.broadcast_object_list(flags, src=0)
        save = flags[0]

    if not save:
        return

    rank_rng = capture_rng(kwargs["device"], kwargs["train_loader"])
    rng_states = [rank_rng]
    if args.parallel:
        rng_states = [None] * dist.get_world_size() if dist_util.is_main_process() else None
        dist.gather_object(rank_rng, rng_states, dst=0)

    if dist_util.is_main_process():
        state = dict(
            epoch=epoch,
            model=unwrap_model(kwargs["model"]).state_dict(),
            ema=[ema.state_dict() for ema in kwargs["ema_models"]],
            optimizers=[optimizer.state_dict() for optimizer in kwargs["optimizers"]],
            schedulers=[scheduler.state_dict() for scheduler in kwargs["schedulers"]],
            scaler=kwargs["trainer"].scaler.state_dict(),
            rng_states=rng_states,
            best_metrics=best_metrics,
        )
        if periodic:
            save_checkpoint(args, epoch, state)
        for name in best_names:
            save_checkpoint(args, epoch, state, name=name)

    dist_util.dist_barrier()
