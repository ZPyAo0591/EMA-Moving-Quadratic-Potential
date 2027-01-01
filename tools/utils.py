import argparse
import random
import os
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


def set_random_seed(args, seed):
    rank = dist.get_rank() if args.parallel else 0
    seed = seed + rank

    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)

    torch.backends.cudnn.deterministic = True
    torch.backends.cudnn.benchmark = False
    if dist_util.is_xla():
        dist_util.set_xla_seed(seed)


def capture_rng(device, loader):
    generator = getattr(loader, "generator", None)
    name, keys, position, has_gauss, gaussian = np.random.get_state()

    # Store NumPy keys as a list for torch.load(weights_only=True).
    return {
        "python": random.getstate(),
        "numpy": (name, keys.tolist(), position, has_gauss, gaussian),
        "torch": torch.get_rng_state(),
        "cuda": torch.cuda.get_rng_state(device) if device.type == "cuda" else None,
        "xla": dist_util.get_xla_rng_state() if device.type == "xla" else None,
        "loader": generator.get_state() if generator is not None else None,
    }


def restore_rng(state, device, loader):
    random.setstate(state["python"])
    name, keys, position, has_gauss, gaussian = state["numpy"]
    np.random.set_state((name, np.asarray(keys, dtype=np.uint32), position, has_gauss, gaussian))
    torch.set_rng_state(state["torch"])

    if device.type == "cuda" and state["cuda"] is not None:
        torch.cuda.set_rng_state(state["cuda"], device)
    if device.type == "xla" and state.get("xla") is not None:
        dist_util.set_xla_rng_state(state["xla"])

    generator = getattr(loader, "generator", None)
    if generator is not None and state["loader"] is not None:
        generator.set_state(state["loader"])


def unwrap_model(model):
    if isinstance(model, torch.nn.parallel.DistributedDataParallel):
        return model.module
    return model


def read_checkpoints(path):
    return torch.load(path, map_location="cpu", weights_only=True, mmap=os.name != "nt")


def checkpoint_run_directory(path):
    folder = Path(path).resolve().parent
    return folder.parent if folder.name == "checkpoints" and not (folder / "config.yaml").is_file() else folder


def load_checkpoint(path, key="last", *, resume=False):
    archive = read_checkpoints(path)
    if "model" in archive:
        if key != "last":
            raise KeyError("Legacy checkpoint files contain a single training state")
        state = archive
    else:
        state = archive[key]
        if resume:
            state = dict(state)
            state["best_metrics"] = {
                name[5:]: snapshot["best_metrics"][name[5:]]
                for name, snapshot in archive.items()
                if name.startswith("best_") and snapshot["step"] <= state["step"]
            }
    if isinstance(state["ema"], list):
        state = dict(state, ema={ema["name"]: ema for ema in state["ema"]})
    if dist_util.is_main_process():
        print(f"Checkpoint loaded: {path} [{key}]")
    return state


# One numeric archive per run.
class RunLog:
    def __init__(self, directory, *, resume=False):
        import json
        self.path = Path(directory) / "data" / "results.npz"
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.tables = {}
        if resume:
            with np.load(self.path, allow_pickle=False) as z:
                schema = json.loads(z["meta_json"].item())
                if schema["version"] != 1:
                    raise ValueError("Unknown results.npz version")
                for table, keys in schema["tables"].items():
                    self.tables[table] = {key: z[f"{table}__{key}"].tolist() for key in keys}

    def append(self, table, **row):
        columns = self.tables.setdefault(table, {})
        n = len(next(iter(columns.values()))) if columns else 0
        for key in row:
            if key not in columns:
                columns[key] = ["" if isinstance(row[key], str) else float("nan")] * n
        for key, col in columns.items():
            value = row.get(key, "" if col and isinstance(col[0], str) else float("nan"))
            if torch.is_tensor(value):
                value = value.detach().item()
            if isinstance(value, np.generic):
                value = value.item()
            if not isinstance(value, (int, float, bool, str)):
                raise TypeError(f"RunLog only accepts scalar data: {table}.{key}")
            col.append(value)

    def lengths(self):
        return {name: len(next(iter(cols.values()))) for name, cols in self.tables.items() if cols}

    def restore(self, lengths):
        for table in list(self.tables):
            if table not in lengths:
                del self.tables[table]
            else:
                if self.lengths()[table] < lengths[table]:
                    raise ValueError("Results archive is shorter than the checkpoint")
                self.tables[table] = {k: v[:lengths[table]] for k, v in self.tables[table].items()}
        if self.lengths() != lengths:
            raise ValueError("Results archive/checkpoint mismatch")

    def flush(self):
        import json, os, tempfile
        arrays = {}
        for table, cols in self.tables.items():
            for key, col in cols.items():
                array = np.asarray(col)
                if array.dtype.kind not in "biufU":
                    raise TypeError(f"Unsafe NPZ dtype for {table}.{key}")
                arrays[f"{table}__{key}"] = array
        arrays["meta_json"] = np.asarray(json.dumps(dict(version=1, tables={k: list(v) for k, v in self.tables.items()})))
        fd, tmp = tempfile.mkstemp(dir=self.path.parent, suffix=".npz")
        try:
            with os.fdopen(fd, "wb") as stream:
                np.savez(stream, **arrays)
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(tmp, self.path)
        finally:
            Path(tmp).unlink(missing_ok=True)


def configured_run_directory(root, config, case, seed):
    path = Path(config).with_suffix("")
    parts = path.parts
    group = Path(*parts[parts.index("configs") + 1:]) if "configs" in parts else Path(path.name)
    case = Path(case or "default")
    if case.is_absolute() or ".." in case.parts:
        raise ValueError("Unsafe case name")
    return Path(root) / group / case / f"seed_{seed:03d}"


def create_run_directory(args):
    """YAML path / case / seed, or a named manual run; never model-based."""
    import uuid
    root = Path(args.logdir)
    if getattr(args, "config", None):
        folder = configured_run_directory(root,args.config,args.case,args.seed)
    else:
        name = args.run_name or datetime.now().strftime("%Y%m%d_%H%M%S") + "_" + uuid.uuid4().hex[:6]
        if Path(name).name != name or name in (".", ".."):
            raise ValueError("run_name must be a single directory name")
        folder = root / "manual" / name / f"seed_{args.seed:03d}"
    if getattr(args, "branch_name", None):
        folder = folder / args.branch_name
    result = [None, None]
    if dist_util.is_main_process():
        try:
            folder.mkdir(parents=True, exist_ok=False)
            (folder / "data").mkdir()
            result[0] = str(folder.resolve())
        except OSError as exc:
            result[1] = str(exc)
    if args.parallel:
        dist.broadcast_object_list(result, src=0, group=dist_util.host_group())
    if result[1]:
        raise RuntimeError(result[1])
    args.logdir = result[0]
    return Path(args.logdir)


def atomic_checkpoint(path, state):
    import os, tempfile
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, suffix=".pth")
    os.close(fd)
    try:
        dist_util.save(state, tmp)
        os.replace(tmp, path)
    finally:
        Path(tmp).unlink(missing_ok=True)


def save_training_checkpoint(args, ctx, epoch, epoch_step, complete, *, numbered=False, names=()):
    trainer=ctx["trainer"]
    rank_rng=capture_rng(ctx["device"],ctx["train_loader"])
    rank_rng["hidden"] = (tuple(t.detach().cpu() for t in trainer.hidden)
                          if not complete and trainer.hidden is not None else None)
    states=[rank_rng]
    if args.parallel:
        states=[None]*args.world_size if dist_util.is_main_process() else None
        dist.gather_object(rank_rng,states,dst=0,group=dist_util.host_group())
    if dist_util.is_main_process():
        log=ctx["log"]
        log.flush()
        state=dict(epoch=epoch,epoch_step=epoch_step,epoch_complete=complete,step=trainer.step,
                   model=unwrap_model(ctx["model"]).state_dict(),ema={e.name:e.state_dict() for e in ctx["emas"]},
                   optimizers=[o.state_dict() for o in trainer.optimizers],schedulers=[s.state_dict() for s in ctx["schedulers"]],
                   scaler=trainer.scaler.state_dict(),rng_states=states,hidden=states[0]["hidden"],
                   log_lengths=log.lengths(),hook_state=ctx["hooks"].state_dict() if ctx["hooks"] else None,
                   best_metrics=ctx["best_metrics"],examples_or_tokens=ctx["examples_or_tokens"])
        path = Path(args.logdir) / "checkpoints.pth"
        archive = read_checkpoints(path) if path.is_file() else {}

        # Discard snapshots beyond the resume point before saving the new trajectory.
        if args.resume and not ctx.get("checkpoint_rebased", False):
            archive = {key: value for key, value in archive.items()
                       if value["step"] <= ctx["checkpoint"]["step"]}
            ctx["checkpoint_rebased"] = True

        archive["last"] = state
        if numbered:
            archive[f"step_{trainer.step:08d}"] = state
            if complete:
                archive[f"epoch_{epoch:04d}"] = state
        for name in names:
            archive[name] = state
        atomic_checkpoint(path, archive)
    dist_util.dist_barrier()
