"""Read and expand experiment YAML files without launching training."""

import os
from argparse import Namespace
from copy import deepcopy
from itertools import product
from pathlib import Path

import yaml

from hooks.training import HOOKS
from tools.flow_matching import SOLVERS


def load_config(path):
    with Path(path).open(encoding="utf-8") as stream:
        config = yaml.safe_load(stream)
    if not isinstance(config, dict) or not isinstance(config.get("base"), dict):
        raise ValueError("Expected a YAML mapping with a base mapping")
    unknown = set(config) - {"runner", "enabled", "seeds", "base", "cases", "matrix", "protocol"}
    if unknown:
        raise ValueError(f"Unknown configuration keys: {sorted(unknown)}")
    if config.get("runner") not in ("train", "synthetic", "replace_one", "fork"):
        raise ValueError("Unknown experiment runner")
    return config


def _resolve_milestones_by_epoch(mapping, total_epoch):
    if not isinstance(mapping, dict):
        raise ValueError("milestones_by_epoch must be a mapping from total_epoch to milestone epochs")
    if total_epoch in mapping:
        key = total_epoch
    elif str(total_epoch) in mapping:
        key = str(total_epoch)
    else:
        raise ValueError(f"total_epoch={total_epoch} is missing from milestones_by_epoch: {sorted(map(str, mapping))}")
    return [int(e) for e in mapping[key]]


def resolve_params(params, runner, world_size=1, grad_accumulation=None):
    params = deepcopy(params)
    if runner not in ("train", "replace_one"):
        return params
    if world_size < 1:
        raise ValueError("world_size must be positive")
    accumulation = params.get("grad_accumulation", 1) if grad_accumulation is None else grad_accumulation
    if accumulation < 1:
        raise ValueError("grad_accumulation must be positive")
    global_batch = params["global_batch_size"]
    divisor = world_size * accumulation
    if global_batch < divisor or global_batch % divisor:
        raise ValueError("global_batch_size must be divisible by world_size * grad_accumulation")
    params.update(batch_size=global_batch // divisor, grad_accumulation=accumulation,
                  parallel=world_size > 1)
    if "final_lr_ratio" in params:
        params["final_lr"] = params["lr"] * params["final_lr_ratio"]
    if "milestones_by_epoch" in params and params["milestones_by_epoch"] is not None:
        params["milestones"] = _resolve_milestones_by_epoch(params["milestones_by_epoch"], params["total_epoch"])
    elif "milestone_fractions" in params:
        params["milestones"] = [round(params["total_epoch"] * f) for f in params["milestone_fractions"]]
    if "warmup_fraction" in params and "total_epoch" in params:
        params["warmup_epochs"] = int(params["total_epoch"] * params["warmup_fraction"])
    return params


def iter_cases(config, *, case=None, seed=None, world_size=1, grad_accumulation=None, include_disabled=False):
    runner = config["runner"]
    cases = config.get("cases", {"default": {}})
    axes = list(config.get("matrix", {}).values())
    if not isinstance(cases, dict) or any(not isinstance(axis, dict) or not axis for axis in axes):
        raise ValueError("cases and matrix axes must be nonempty mappings")
    for case_name, overrides in cases.items():
        for options in product(*(axis.items() for axis in axes)):
            params = deepcopy(config["base"])
            params.update(deepcopy(overrides))
            labels = [case_name]
            for label, values in options:
                labels.append(label)
                params.update(deepcopy(values))
            enabled = config.get("enabled", True) and params.pop("enabled", True)
            if not enabled and not include_disabled:
                continue
            seeds = params.pop("seeds", config.get("seeds", [0]))
            if not seeds or len(seeds) != len(set(seeds)):
                raise ValueError("seeds must be nonempty and distinct")
            name = "/".join(map(str, labels))
            if case is not None and name != case:
                continue
            if seed is not None and seed not in seeds:
                continue
            params = resolve_params(params, runner, world_size, grad_accumulation)
            for run_seed in seeds if seed is None else [seed]:
                yield {
                    "case": name,
                    "runner": runner,
                    "enabled": enabled,
                    "params": {**deepcopy(params), "seed": run_seed},
                    "protocol": deepcopy(config.get("protocol", {})),
                }


def merge_args(options, defaults, argv):
    """Apply YAML/checkpoint defaults, then explicit command-line overrides."""
    values = {**vars(options), **deepcopy(defaults)}
    cli_overrides = []
    for token in argv:
        if token.startswith("--"):
            name = token[2:].split("=", 1)[0]
            if name in vars(options):
                values[name] = getattr(options, name)
                cli_overrides.append(name)
    values["_cli_overrides"] = cli_overrides
    return Namespace(**values)


def resolve_args(args, protocol=None):
    cli_overrides = set(getattr(args, "_cli_overrides", ()))
    if hasattr(args, "_cli_overrides"):
        delattr(args, "_cli_overrides")
    args.protocol = protocol or getattr(args, "protocol", {})
    for key in ("vae_path","fid_reference_data_dir","sampling_seed","cfg_scale","bn_policy","eval_steps","checkpoint_steps","checkpoint_epochs","replacements_per_base","replacement_seed"):
        if getattr(args,key,None) is None and key in args.protocol:
            setattr(args,key,args.protocol[key])
    if "sampling_seed" in args.protocol and args.sampling_seed == 2026:
        args.sampling_seed = args.protocol["sampling_seed"]
    args.clean_eval = args.clean_eval or args.protocol.get("clean_eval",False)
    args.seed = 0 if args.seed is None else args.seed
    args.world_size = int(os.environ.get("WORLD_SIZE", "1"))
    args.parallel = args.world_size > 1
    if args.grad_accumulation < 1:
        raise ValueError("grad_accumulation must be positive")
    divisor = args.world_size * args.grad_accumulation
    if args.global_batch_size is None:
        args.global_batch_size = args.batch_size * divisor
    if args.global_batch_size < divisor or args.global_batch_size % divisor:
        raise ValueError("global_batch_size must be divisible by world_size * grad_accumulation")
    args.batch_size = args.global_batch_size // divisor
    if args.loss is None:
        args.loss = "mse" if args.task == "generation" else "cross_entropy"
    if args.eval_every is None:
        args.eval_every = 0 if args.task == "generation" else 1
    # Hooks are opt-in. An explicit --hook false overrides every diagnostic.
    if args.hook is None:
        args.hook = bool(args.protocol.get("hooks")) or args.hooks is not None or args.spectrum is True
    if args.hook:
        args.hooks = list(dict.fromkeys(
            args.hooks if args.hooks is not None else args.protocol.get("hooks", ["tracking", "potential"])
        ))
        if args.spectrum is True and "spectrum" not in args.hooks:
            args.hooks.append("spectrum")
        if args.spectrum is False:
            args.hooks = [name for name in args.hooks if name != "spectrum"]
        unknown = set(args.hooks) - set(HOOKS)
        if unknown:
            raise ValueError(f"Unknown hooks: {unknown}")
    else:
        args.hooks = []
    args.spectrum = "spectrum" in args.hooks
    args.hook = bool(args.hooks)
    args.clean_eval = args.clean_eval or "generalization_gap" in args.hooks
    args.bn_policy = args.bn_policy or "copy"
    args.cfg_scale = 1. if args.cfg_scale is None else args.cfg_scale
    if not args.train and not args.eval:
        raise ValueError("Enable training or evaluation")
    if not args.train and not args.resume:
        raise ValueError("Evaluation-only mode requires --resume")
    if args.task == "generation":
        if args.solver not in SOLVERS or min(args.sample_steps, args.sample_size, args.num_samples) < 1:
            raise ValueError(f"Generation evaluation requires positive sampling sizes and a supported solver: {SOLVERS}")
        args.save_best = False
        if args.cfg_scale != 1 and (not args.class_cond or args.drop_label_prob <= 0):
            raise ValueError("CFG requires positive class-label dropout")
        if (args.eval or args.sample_freq>0) and args.dataset == "imagenet_latent" and not (args.vae or args.vae_path):
            raise ValueError("Confirm the encoder VAE and set --vae ema/mse or --vae_path before latent FID runs")
    if args.log_every < 1 or args.flush_every < 1 or min(args.eval_every,args.save_every,args.sample_freq)<0:
        raise ValueError("Invalid logging/evaluation intervals")
    if len(set(args.ema_decay)) != len(args.ema_decay) or any(not 0<=d<1 for d in args.ema_decay):
        raise ValueError("Invalid constant EMA grid")
    if "milestones" not in cli_overrides:
        by_epoch = getattr(args, "milestones_by_epoch", None)
        fractions = getattr(args, "milestone_fractions", None)
        if by_epoch is not None:
            args.milestones = _resolve_milestones_by_epoch(by_epoch, args.total_epoch)
        elif fractions is not None and ("total_epoch" in cli_overrides or getattr(args, "milestones", None) is None):
            args.milestones = [round(args.total_epoch * f) for f in fractions]
    return args


def relative_lr(args, record, argv, run):
    from tools.utils import configured_run_directory
    spec=record["params"]
    source=Path(args.config).parent/spec["source"]
    source_case=spec.get("source_case","reference")
    source_dir=configured_run_directory(args.logdir,source,source_case,spec["seed"])
    checkpoint=source_dir/"checkpoints.pth"
    checkpoint_key=f"epoch_{spec['fork_epoch']:04d}"
    if not checkpoint.is_file():
        checkpoint=source_dir/"checkpoints"/f"{checkpoint_key}.pth"
        checkpoint_key="last"
    if not checkpoint.is_file():
        raise FileNotFoundError(f"Run the source case first: {checkpoint}")
    saved=yaml.safe_load((source_dir/"config.yaml").read_text())
    if saved.get("scheduler")!="constant" or saved.get("relative_lr_fork"):
        raise ValueError("Relative-LR forks require the original constant-LR source trajectory")
    for ratio in spec["ratios"]:
        if ratio==1. and record["protocol"].get("reuse_ratio_one"):
            print(f"Reuse ratio=1 source run: {source_dir}")
            continue
        branch=merge_args(args, saved, argv)
        branch.config=args.config
        branch.logdir=args.logdir
        branch.case=f"{record['case']}/ratio_{ratio:g}"
        branch.seed=spec["seed"]
        branch.resume=None
        branch.fork_checkpoint=str(checkpoint)
        branch.fork_checkpoint_key=checkpoint_key
        branch.relative_lr_fork=True
        branch.fork_epoch=spec["fork_epoch"]
        branch.lr=saved["lr"]*ratio
        branch.scheduler="constant"
        branch.warmup_steps=0
        branch.warmup_epochs=None
        branch.warmup_fraction=None
        branch.total_epoch=spec["total_epoch"]
        branch.total_steps=None
        branch.total_tokens=None
        branch.protocol={**saved.get("protocol",{}),**record["protocol"],"source_run":str(source_dir),"lr_ratio":ratio}
        run(resolve_args(branch, branch.protocol))
