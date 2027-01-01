"""Precompile unique AWS Trainium (XLA) graph signatures in isolated subprocesses."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import yaml

from configs.yaml_config import iter_cases, load_config, merge_args, resolve_args
import main
from tools.utils import str2bool

SUPPORTED_RUNNERS = ("train", "replace_one", "fork")


def _parse_args(argv=None):
    parser = argparse.ArgumentParser(
        description="Precompile unique Trainium XLA graphs across enabled YAML configs",
        allow_abbrev=False,
    )
    parser.add_argument(
        "--config", type=str, nargs="*", default=None,
        help="YAML config path(s) under configs/; defaults to all configs/**/*.yaml",
    )
    parser.add_argument(
        "--case", type=str, nargs="*", default=None,
        help="Optional case name filter(s); defaults to all enabled cases",
    )
    parser.add_argument(
        "--steps", type=int, default=2,
        help="Optimizer steps per precompile job (default: 2)",
    )
    parser.add_argument(
        "--include_eval", type=str2bool, default=True,
        help="Run one evaluation pass per job to cache eval graphs",
    )
    parser.add_argument(
        "--nproc_per_node", type=int, default=1,
        help="Workers per job; uses torchrun when > 1",
    )
    parser.add_argument(
        "--use_parallel_compile", action="store_true",
        help="Prepend neuron_parallel_compile to each job command",
    )
    parser.add_argument(
        "--cache_url", type=str, default=None,
        help="Optional NEURON_COMPILE_CACHE_URL override",
    )
    parser.add_argument(
        "--no_dedup", action="store_true",
        help="Disable graph-signature deduplication and run every matched case",
    )
    parser.add_argument(
        "--dry_run", action="store_true",
        help="Print selected precompile jobs without executing them",
    )
    args = parser.parse_args(argv)
    if args.steps < 1:
        raise ValueError("--steps must be >= 1")
    if args.nproc_per_node < 1:
        raise ValueError("--nproc_per_node must be >= 1")
    return args


def _resolve_config_paths(config_args):
    if config_args:
        paths = [Path(p) for p in config_args]
        for path in paths:
            if not path.is_file():
                raise FileNotFoundError(f"Config file not found: {path}")
        return paths
    return sorted(Path("configs").rglob("*.yaml"))


def _resolve_fork_record(cfg_path, record, base_opts, world_size):
    """Resolve a fork case against its referenced source config and case."""
    spec = record["params"]
    source_path = cfg_path.parent / spec["source"]
    source_case = spec.get("source_case", "reference")
    source_cfg = load_config(source_path)
    matched = list(iter_cases(
        source_cfg, case=source_case, seed=spec["seed"], world_size=world_size,
    ))
    if not matched:
        raise ValueError(f"Missing source case {source_case!r} in {source_path}")
    src = matched[0]
    merged_params = {**src["params"], "scheduler": "constant", "total_epoch": spec["total_epoch"]}
    merged_protocol = {**src["protocol"], **record["protocol"]}
    args = merge_args(base_opts, merged_params, [])
    args.config = str(source_path)
    args.case = source_case
    args.seed = spec["seed"]
    args = resolve_args(args, merged_protocol)
    return args, merged_params, merged_protocol, source_path, source_case


def _graph_signature(args, nproc_per_node):
    return (
        args.task,
        args.dataset,
        args.model,
        args.batch_size,
        args.global_batch_size,
        args.optim,
        args.amp,
        args.precision,
        args.augmentation,
        getattr(args, "mixup", 0.0),
        getattr(args, "cutmix", 0.0),
        getattr(args, "label_smoothing", 0.0),
        getattr(args, "loss", None),
        len(getattr(args, "ema_decay", ())) + len(getattr(args, "ema_methods", ())),
        bool(getattr(args, "hook", False)),
        tuple(sorted(getattr(args, "hooks", ()) or ())),
        nproc_per_node,
    )


def _discover_jobs(args):
    base_opts = main.parse_args(["--device", "xla"])
    case_filters = set(args.case) if args.case else None
    config_paths = _resolve_config_paths(args.config)
    jobs = []
    seen_signatures = set()
    seen_cases = set()

    prev_world_size = os.environ.get("WORLD_SIZE")
    os.environ["WORLD_SIZE"] = str(args.nproc_per_node)
    try:
        for cfg_path in config_paths:
            cfg = load_config(cfg_path)
            runner = cfg.get("runner")
            if runner not in SUPPORTED_RUNNERS:
                continue
            for record in iter_cases(cfg, world_size=args.nproc_per_node):
                case_name = record["case"]
                if case_filters is not None and case_name not in case_filters:
                    continue
                case_key = (cfg_path.as_posix(), case_name)
                if case_key in seen_cases:
                    continue
                seen_cases.add(case_key)

                if runner == "fork":
                    resolved, exec_params, exec_protocol, exec_cfg, exec_case = _resolve_fork_record(
                        cfg_path, record, base_opts, args.nproc_per_node,
                    )
                else:
                    resolved = merge_args(base_opts, record["params"], [])
                    resolved.config = cfg_path.as_posix()
                    resolved.case = case_name
                    resolved.seed = record["params"]["seed"]
                    resolved = resolve_args(resolved, record["protocol"])
                    exec_params = record["params"]
                    exec_protocol = record["protocol"]
                    exec_cfg = cfg_path
                    exec_case = case_name

                sig = _graph_signature(resolved, args.nproc_per_node)
                if not args.no_dedup and sig in seen_signatures:
                    continue
                seen_signatures.add(sig)
                jobs.append({
                    "config": cfg_path.as_posix(),
                    "case": case_name,
                    "runner": runner,
                    "seed": resolved.seed,
                    "exec_config": exec_cfg.as_posix(),
                    "exec_case": exec_case,
                    "params": exec_params,
                    "protocol": exec_protocol,
                    "signature": sig,
                })
    finally:
        if prev_world_size is None:
            os.environ.pop("WORLD_SIZE", None)
        else:
            os.environ["WORLD_SIZE"] = prev_world_size
    return jobs


def _build_command(job, args, tmpdir):
    cfg_arg = job["exec_config"]
    case_arg = job["exec_case"]
    if job["runner"] == "replace_one":
        # Convert replace_one to a single-trajectory train YAML so --total_steps works.
        temp_cfg_path = Path(tmpdir) / "replace_one_train.yaml"
        temp_cfg = {
            "runner": "train",
            "seeds": [job["seed"]],
            "base": job["params"],
            "cases": {case_arg: {}},
            "protocol": job["protocol"],
        }
        temp_cfg_path.write_text(yaml.safe_dump(temp_cfg, sort_keys=False), encoding="utf-8")
        cfg_arg = str(temp_cfg_path)

    main_py = str(Path(__file__).resolve().parent / "main.py")
    if args.nproc_per_node > 1:
        cmd = ["torchrun", f"--nproc_per_node={args.nproc_per_node}", main_py]
        parallel_flag = "true"
    else:
        cmd = [sys.executable, main_py]
        parallel_flag = "false"

    cmd.extend([
        "--config", cfg_arg,
        "--case", case_arg,
        "--seed", str(job["seed"]),
        "--device", "xla",
        "--parallel", parallel_flag,
        "--total_steps", str(args.steps),
        "--eval", "true" if args.include_eval else "false",
        "--save_every", "0",
        "--save_best", "false",
        "--sample_freq", "0",
        "--logdir", str(tmpdir),
    ])
    if args.use_parallel_compile:
        cmd = ["neuron_parallel_compile", *cmd]
    return cmd


def _run_jobs(jobs, args):
    total = len(jobs)
    env = os.environ.copy()
    if args.cache_url:
        env["NEURON_COMPILE_CACHE_URL"] = args.cache_url

    succeeded = []
    failed = []
    overall_start = time.monotonic()

    for idx, job in enumerate(jobs, 1):
        label = f"{job['config']} :: {job['case']} (seed={job['seed']})"
        print(f"[{idx}/{total}] Precompiling {label} ...", flush=True)
        start = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="precompile_trainium_") as tmpdir:
            cmd = _build_command(job, args, tmpdir)
            proc = subprocess.run(cmd, env=env, check=False)
        elapsed = time.monotonic() - start
        if proc.returncode == 0:
            print(f"[{idx}/{total}] OK ({elapsed:.1f}s): {label}", flush=True)
            succeeded.append((label, elapsed))
        else:
            print(
                f"[{idx}/{total}] FAILED (code={proc.returncode}, {elapsed:.1f}s): {label}",
                flush=True,
            )
            failed.append((label, proc.returncode, elapsed))

    total_elapsed = time.monotonic() - overall_start
    print(
        f"\nPrecompilation summary: {len(succeeded)} succeeded, {len(failed)} failed "
        f"({total_elapsed:.1f}s total).",
        flush=True,
    )
    if failed:
        print("Failed jobs:", flush=True)
        for label, code, elapsed in failed:
            print(f"  - {label} (exit={code}, {elapsed:.1f}s)", flush=True)
        return 1
    return 0


def run_cli(argv=None):
    args = _parse_args(argv)
    jobs = _discover_jobs(args)
    if not jobs:
        print("No matching enabled training jobs found.")
        return 0
    if args.dry_run:
        mode = "all matched cases (--no_dedup)" if args.no_dedup else "unique graph signatures"
        print(f"Discovered {len(jobs)} {mode}:")
        for idx, job in enumerate(jobs, 1):
            print(f"[{idx}/{len(jobs)}] {job['config']} :: {job['case']} (seed={job['seed']}) -> {job['signature']}")
        return 0
    return _run_jobs(jobs, args)


if __name__ == "__main__":
    raise SystemExit(run_cli())
