"""Single entry point for training, evaluation and experiment configurations."""
import argparse
import math
import os
from pathlib import Path
import sys

import torch
import torch.distributed as dist
from torch.nn.parallel import DistributedDataParallel as DDP
from tqdm import tqdm
import yaml

from configs.yaml_config import load_config, iter_cases, merge_args, resolve_args, relative_lr
from datasets.data_loader import DATASETS, ReferenceImages
from datasets.augmentation import AUGMENTATIONS
from datasets.sampling import build_training_dataset
from models.factory import MODEL_CONSTRUCTORS, build_model
from optimizers import create_optimizer, build_schedulers
from tools import dist_util
from tools.ema import build_emas
from tools.flow_matching import FlowMatching, SOLVERS
from tools.losses import Loss
from tools.trainer import Trainer, replace_one
from tools.utils import (RunLog, checkpoint_run_directory, create_run_directory, load_checkpoint, restore_rng,
                         save_config, save_training_checkpoint, set_random_seed,
                         str2bool, unwrap_model)
from evaluations.evaluator import Evaluator
from evaluations.fid_cache import default_ref_batch
from evaluations.metrics import evaluate_run, preview
from hooks.training import HOOKS, TrainingHooks


def parse_args(argv=None):
    parser = argparse.ArgumentParser(
        description="Train and evaluate classification, generation, and language models",
        allow_abbrev=False,
    )

    # Experiment configuration
    parser.add_argument("--config", type=str, default=None, help="Experiment YAML file")
    parser.add_argument("--case", type=str, default=None, help="Select one YAML case")
    parser.add_argument("--list_cases", action="store_true", help="List experiment cases without training")
    parser.add_argument("--include_disabled", action="store_true", help="Include disabled YAML cases")

    # Training and evaluation modes
    parser.add_argument("--train", type=str2bool, default=True, help="Enable training")
    parser.add_argument("--eval", type=str2bool, default=True, help="Enable evaluation")

    # Task and dataset
    parser.add_argument("--task", type=str, default="classification", choices=["classification", "generation", "language"], help="Training task")
    parser.add_argument("--dataset", type=str, default="cifar10", choices=DATASETS, help="Dataset to train on")
    parser.add_argument("--data_dir", type=str, default="./data", help="Dataset directory")
    parser.add_argument("--seed", type=int, default=None, help="Random seed (all YAML seeds if omitted; 0 for manual runs)")
    parser.add_argument("--download", type=str2bool, default=True, help="Download supported datasets")
    parser.add_argument("--train_size", type=int, default=None, help="Training subset size")
    parser.add_argument("--val_size", type=int, default=0, help="Validation subset size")
    parser.add_argument("--split_seed", type=int, default=2026, help="Dataset split seed")
    parser.add_argument("--split_strategy", type=str, default="stratified_nested", help="Dataset split strategy")
    parser.add_argument("--sampling", choices=["wr", "rr"], default="rr", help="With-replacement sampling or random reshuffling")

    # Data augmentation
    parser.add_argument("--augmentation", choices=[*AUGMENTATIONS, "auto"], default="standard", help="Training augmentation")
    parser.add_argument("--interpolation", type=str, default="bilinear", help="Image interpolation")
    parser.add_argument("--autoaugment_policy", type=str, default="cifar10", help="AutoAugment policy")
    parser.add_argument("--cutout_length", type=int, default=16, help="Cutout side length")
    parser.add_argument("--cutout_holes", type=int, default=1, help="Number of Cutout holes")
    parser.add_argument("--randaugment_n", type=int, default=2, help="Number of RandAugment operations")
    parser.add_argument("--randaugment_m", type=int, default=9, help="RandAugment magnitude")
    parser.add_argument("--random_erasing", type=float, default=0.0, help="Random erasing probability")
    parser.add_argument("--mixup_alpha", type=float, default=0.0, help="Mixup alpha (0 disables Mixup)")
    parser.add_argument("--cutmix_alpha", type=float, default=0.0, help="CutMix alpha (0 disables CutMix)")
    parser.add_argument("--mixup_prob", type=float, default=1.0, help="Probability of batch mixing")

    # Model architecture
    parser.add_argument("--model", type=str, choices=list(MODEL_CONSTRUCTORS), default="resnet18", help="Model architecture")
    parser.add_argument("--pretrained", type=str2bool, default=False, help="Use pretrained weights (not supported in scratch benchmarks)")
    parser.add_argument("--activation", choices=["relu", "gelu", "silu", "softplus", "tanh"], default=None, help="Hidden activation (None uses the model default)")
    parser.add_argument("--norm", choices=["layernorm", "rmsnorm"], default=None, help="Transformer normalization (None uses the model default)")
    parser.add_argument("--spectral_norm", type=str2bool, default=False, help="Enable spectral normalization for MLP or LeNet")
    parser.add_argument("--qk_norm", type=str2bool, default=False, help="Normalize attention queries and keys")
    parser.add_argument("--dropout", type=float, default=None, help="Dropout probability (None uses the model default)")
    parser.add_argument("--drop_path", type=float, default=0.0, help="Stochastic depth probability")

    # Image models
    parser.add_argument("--in_chans", type=int, default=None, help="Input channels (inferred from dataset)")
    parser.add_argument("--image_size", type=int, default=None, help="Image size (inferred from dataset)")
    parser.add_argument("--num_classes", type=int, default=None, help="Number of classes (inferred from dataset)")
    parser.add_argument("--stem", choices=["cifar", "imagenet"], default=None, help="CNN input stem")
    parser.add_argument("--hidden_dims", type=int, nargs="*", default=[256, 256], help="MLP hidden widths")
    parser.add_argument("--pool", choices=["max", "avg"], default="max", help="LeNet pooling")
    parser.add_argument("--patch_size", type=int, default=None, help="ViT or DiT patch size")
    parser.add_argument("--dit_hidden_size", type=int, default=None, help="Custom DiT hidden width")
    parser.add_argument("--dit_depth", type=int, default=None, help="Custom DiT depth")
    parser.add_argument("--dit_num_heads", type=int, default=None, help="Custom DiT attention heads")
    parser.add_argument("--model_channels", type=int, default=None, help="U-Net base width")
    parser.add_argument("--channel_mult", type=int, nargs="*", default=None, help="U-Net channel multipliers")
    parser.add_argument("--attention_levels", type=int, nargs="*", default=None, help="U-Net attention levels")
    parser.add_argument("--groups", type=int, default=None, help="U-Net GroupNorm groups")
    parser.add_argument("--num_heads", type=int, default=None, help="U-Net attention heads")

    # Conditional generation
    parser.add_argument("--class_cond", type=str2bool, default=False, help="Enable class-conditional generation")
    parser.add_argument("--drop_label_prob", type=float, default=0.1, help="Class-label dropout probability for CFG")

    # Language models
    parser.add_argument("--language_format", type=str, default=None, help="Language corpus format")
    parser.add_argument("--token_dir", type=str, default=None, help="Preprocessed token directory")
    parser.add_argument("--tokenizer", type=str, default=None, help="Tokenizer identifier")
    parser.add_argument("--tie_weights", type=str2bool, default=None, help="Tie token embedding and output weights")
    parser.add_argument("--bptt", type=int, default=35, help="Tokens per training window")
    parser.add_argument("--block_size", type=int, default=1024, help="Maximum transformer context length")
    parser.add_argument("--emsize", type=int, default=200, help="Custom LSTM embedding width")
    parser.add_argument("--nhid", type=int, default=200, help="Custom LSTM hidden width")
    parser.add_argument("--nlayers", type=int, default=2, help="Custom LSTM layers")
    parser.add_argument("--n_layer", type=int, default=6, help="Custom language transformer layers")
    parser.add_argument("--n_head", type=int, default=6, help="Custom language transformer heads")
    parser.add_argument("--n_embd", type=int, default=384, help="Custom language transformer width")
    parser.add_argument("--intermediate_size", type=int, default=1024, help="Custom Llama intermediate width")

    # Loss function
    parser.add_argument("--loss", choices=["cross_entropy", "mse"], default=None, help="Training loss (inferred from task)")
    parser.add_argument("--label_smoothing", type=float, default=0.0, help="Cross-entropy label smoothing")

    # Optimizer
    parser.add_argument("--optim", choices=["sgd", "sgdm", "signsgd", "adam", "adamw", "lion", "muon"], default="adamw", help="Training optimizer")
    parser.add_argument("--lr", type=float, default=1e-3, help="Learning rate")
    parser.add_argument("--weight_decay", type=float, default=0.0, help="Weight decay")
    parser.add_argument("--weight_decay_policy", choices=["auto", "all", "standard_no_decay"], default="auto", help="Parameter weight-decay grouping policy")
    parser.add_argument("--momentum", type=float, default=None, help="Optimizer momentum")
    parser.add_argument("--betas", type=float, nargs=2, default=None, help="Adam, AdamW or Lion beta values")
    parser.add_argument("--eps", type=float, default=None, help="Optimizer epsilon")
    parser.add_argument("--adam_eps", type=float, default=1e-8, help="Auxiliary AdamW epsilon")
    parser.add_argument("--nesterov", type=str2bool, default=None, help="Enable Nesterov momentum")
    parser.add_argument("--decoupled_wd", type=str2bool, default=True, help="Use decoupled weight decay in SignSGD")
    parser.add_argument("--ns_steps", type=int, default=5, help="Muon Newton-Schulz iterations")
    parser.add_argument("--muon_eps", type=float, default=None, help="Muon epsilon")
    parser.add_argument("--muon_adjust_lr_fn", type=str, default="match_rms_adamw", help="Muon learning-rate adjustment")

    # Learning-rate schedule
    parser.add_argument("--scheduler", choices=["constant", "step", "multistep", "cosine", "wsd"], default="cosine", help="Learning-rate schedule")
    parser.add_argument("--warmup_steps", type=int, default=None, help="Warmup optimizer steps")
    parser.add_argument("--warmup_epochs", type=int, default=None, help="Warmup epochs")
    parser.add_argument("--warmup_fraction", type=float, default=None, help="Warmup fraction of training")
    parser.add_argument("--final_lr", type=float, default=0.0, help="Final learning rate")
    parser.add_argument("--final_lr_ratio", type=float, default=None, help="Final-to-peak learning-rate ratio")
    parser.add_argument("--decay_epoch", type=int, default=50, help="Step-decay interval in epochs")
    parser.add_argument("--lr_gamma", type=float, default=0.1, help="Multiplicative LR decay")
    parser.add_argument("--milestones", type=int, nargs="*", default=None, help="MultiStep milestones in epochs")
    parser.add_argument("--milestone_fractions", type=float, nargs="*", default=None, help="MultiStep milestone fractions")
    parser.add_argument("--stable_fraction", type=float, default=None, help="WSD stable fraction")
    parser.add_argument("--decay_fraction", type=float, default=0.2, help="WSD decay fraction")
    parser.add_argument("--decay_shape", choices=["linear", "cosine"], default="linear", help="WSD decay shape")

    # Training
    parser.add_argument("--total_epoch", type=int, default=20, help="Training epochs")
    parser.add_argument("--total_steps", type=int, default=None, help="Optimizer-step budget")
    parser.add_argument("--total_tokens", type=int, default=None, help="Language training token budget")
    parser.add_argument("--batch_size", type=int, default=128, help="Micro-batch size per rank")
    parser.add_argument("--global_batch_size", type=int, default=None, help="Global batch per optimizer update")
    parser.add_argument("--num_workers", type=int, default=2, help="DataLoader workers")
    parser.add_argument("--device", choices=["auto", "cuda", "xla", "cpu"], default="xla", help="Accelerator backend")
    parser.add_argument("--parallel", type=str2bool, default=False, help="Distributed training with torchrun")
    parser.add_argument("--amp", type=str2bool, default=False, help="Enable automatic mixed precision")
    parser.add_argument("--precision", choices=["fp16", "bf16"], default="fp16", help="AMP compute dtype")
    parser.add_argument("--grad_accumulation", type=int, default=1, help="Micro-batches per optimizer update")
    parser.add_argument("--grad_clip", type=float, default=None, help="Maximum gradient norm")

    # EMA
    parser.add_argument("--ema_decay", type=float, nargs="*", default=[0.999], help="Constant EMA decay rates")
    parser.add_argument("--ema_methods", type=str, nargs="*", default=[], help="Additional EMA schedules")

    # Optional theoretical diagnostics
    parser.add_argument("--hook", type=str2bool, default=None, help="Enable hooks (otherwise follow YAML; off for manual runs)")
    parser.add_argument("--hooks", type=str, nargs="*", default=None, choices=HOOKS, help="Select individual theoretical diagnostics")
    parser.add_argument("--hook_emas", type=str, nargs="*", default=None, help="EMA identifiers to diagnose")
    parser.add_argument("--spectrum", type=str2bool, default=None, help="Override the optional historical-kernel spectrum hook")
    parser.add_argument("--probe_size", type=int, default=256, help="Fixed prediction probe size")

    # Replace-one experiments
    parser.add_argument("--fork_epoch", type=int, default=0, help="Epoch at which to replace one training example")
    parser.add_argument("--replacements_per_base", type=int, default=None, help="Replacement pairs per base trajectory")
    parser.add_argument("--replacement_seed", type=int, default=None, help="Replacement selection seed")

    # Latent flow matching and VAE
    parser.add_argument("--latent_path", type=str, default=None, help="HDF5 latent dataset path")
    parser.add_argument("--latent_scale", type=float, default=1.0, help="Latent scaling factor")
    parser.add_argument("--vae", choices=["ema", "mse"], default=None, help="Stable Diffusion VAE variant")
    parser.add_argument("--vae_path", type=str, default=None, help="Local VAE path or model identifier")
    parser.add_argument("--vae_local_files_only", type=str2bool, default=True, help="Load VAE from local files only")
    parser.add_argument("--pixel_image_size", type=int, default=None, help="Decoded image size")

    # Flow matching sampling
    parser.add_argument("--solver", choices=SOLVERS, default="heun2", help="ODE solver")
    parser.add_argument("--sample_size", type=int, default=16, help="Preview or FID sampling batch")
    parser.add_argument("--sample_steps", type=int, default=50, help="ODE integration steps")
    parser.add_argument("--sample_freq", type=int, default=0, help="Preview interval in epochs")
    parser.add_argument("--sampling_seed", type=int, default=2026, help="Shared generation sampling seed")
    parser.add_argument("--cfg_scale", type=float, default=None, help="Classifier-free guidance scale")
    parser.add_argument("--cfg_interval", type=float, nargs=2, default=None, help="CFG time interval")

    # Evaluation
    parser.add_argument("--eval_every", type=int, default=None, help="Evaluation interval in epochs")
    parser.add_argument("--eval_steps", type=int, nargs="*", default=None, help="Evaluation optimizer steps")
    parser.add_argument("--num_samples", type=int, default=50000, help="Number of generated images for FID")
    parser.add_argument("--ref_batch", type=str, default=None, help="FID reference cache")
    parser.add_argument("--fid_reference_data_dir", type=str, default=None, help="Raw RGB reference dataset path")
    parser.add_argument("--bn_policy", choices=["copy", "recalibrate"], default=None, help="BatchNorm evaluation policy")
    parser.add_argument("--clean_eval", type=str2bool, default=False, help="Evaluate the training split without augmentation")

    # Logging and checkpoints
    parser.add_argument("--logdir", type=str, default="./log", help="Root directory for run logs")
    parser.add_argument("--run_name", type=str, default=None, help="Manual run name")
    parser.add_argument("--log_every", type=int, default=1, help="Training statistics interval in optimizer steps")
    parser.add_argument("--flush_every", type=int, default=4096, help="NPZ flush interval in optimizer steps")
    parser.add_argument("--resume", type=str, default=None, help="Checkpoint archive for training or evaluation")
    parser.add_argument("--checkpoint_key", type=str, default="last", help="Training state in the checkpoint archive")
    parser.add_argument("--save_every", type=int, default=0, help="Checkpoint interval in epochs")
    parser.add_argument("--checkpoint_steps", type=int, nargs="*", default=None, help="Checkpoint optimizer steps")
    parser.add_argument("--checkpoint_epochs", type=int, nargs="*", default=None, help="Checkpoint epochs")
    parser.add_argument("--save_best", type=str2bool, default=True, help="Save best classification or language checkpoints")

    return parser.parse_args(argv)


def init(args):
    dist_util.set_device_preference(getattr(args, "device", "auto"))
    if args.parallel:
        dist_util.setup_dist()

    device = dist_util.dev()
    if device.type == "xla":
        if any(os.environ.get(key, "").lower() in ("1", "true") for key in ("XLA_USE_BF16", "XLA_DOWNCAST_BF16")):
            raise ValueError("Disable global XLA BF16 downcasting to preserve FP32 EMA weights")
        if args.amp and args.precision != "bf16":
            raise ValueError("Use --precision bf16 or --amp false on XLA")
    set_random_seed(args, args.seed)
    bundle = build_training_dataset(args, device)
    model = build_model(args).to(device)

    fork_path = getattr(args, "fork_checkpoint", None)
    checkpoint_path = args.resume or fork_path
    checkpoint_key = args.checkpoint_key if args.resume else getattr(args, "fork_checkpoint_key", "last")
    checkpoint = load_checkpoint(checkpoint_path, checkpoint_key, resume=bool(args.resume and args.train)) if checkpoint_path else None
    if checkpoint:
        if "log_lengths" not in checkpoint:
            raise ValueError("This entry point expects the NPZ/checkpoint format")
        model.load_state_dict(checkpoint["model"])

    if args.parallel:
        if device.type == "xla":
            model = DDP(model, gradient_as_bucket_view=True, broadcast_buffers=False)
        else:
            model = DDP(model, device_ids=[device.index] if device.type == "cuda" else None)

    # EMA models
    args.effective_N = bundle["N"]
    ema_bank = []
    if dist_util.is_main_process():
        ema_bank = build_emas(args, model, args.effective_N, args.global_batch_size)
        if checkpoint:
            states = checkpoint["ema"]
            if {ema.name for ema in ema_bank} != set(states):
                raise ValueError("EMA names do not match the checkpoint")
            for ema in ema_bank:
                ema.load_state_dict(states[ema.name])
        args.ema_bank = [
            dict(name=ema.name, method=ema.method, decay=ema.decay, delta=ema.delta)
            for ema in ema_bank
        ]
    predictors = [("online", unwrap_model(model))] + [(ema.name, ema.ema_model) for ema in ema_bank]

    # Loss and training budget
    flow = None
    if args.task == "generation":
        flow = FlowMatching(
            latent=args.dataset == "imagenet_latent", latent_scale=args.latent_scale,
            vae=args.vae, vae_path=args.vae_path, local_files_only=args.vae_local_files_only,
            num_classes=args.num_classes if args.class_cond else None,
        )
    criterion = Loss(args.loss, args.label_smoothing, task=args.task,
                     flow_matching=flow, class_cond=args.class_cond)

    if args.total_steps is not None:
        args.planned_steps = args.total_steps
    elif args.total_tokens is not None:
        args.planned_steps = math.ceil(args.total_tokens / (args.global_batch_size * args.bptt))
    else:
        args.planned_steps = args.total_epoch * math.ceil(len(bundle["train_loader"]) / args.grad_accumulation)
    if args.planned_steps < 1:
        raise ValueError("Empty training budget")

    # Logging
    if args.resume:
        args.logdir = str(checkpoint_run_directory(args.resume))
    else:
        create_run_directory(args)
    log = RunLog(args.logdir, resume=bool(args.resume)) if dist_util.is_main_process() else None
    if checkpoint and args.train and log and args.resume:
        log.restore(checkpoint["log_lengths"])
    if log and not args.resume and args.train_size is not None and "train_ids" in bundle:
        for role, ids in (("train", bundle["train_ids"]), ("val", bundle["val_ids"])):
            for index in ids:
                log.append("split", role=role, index=int(index))
    if dist_util.is_main_process() and (args.train or not args.resume):
        save_config(args)
    args.precision = torch.float16 if args.precision == "fp16" else torch.bfloat16

    # FID reference
    fid = None
    if args.task == "generation" and args.eval and dist_util.is_main_process():
        latent = args.dataset == "imagenet_latent"
        ref_dataset = "imagenet" if latent else args.dataset
        ref_size = (args.pixel_image_size or args.image_size * 8) if latent else args.image_size
        if latent and not args.fid_reference_data_dir:
            raise ValueError("Latent FID requires --fid_reference_data_dir")
        reference = ReferenceImages(ref_dataset, args.fid_reference_data_dir or args.data_dir,
                                    "train", image_size=ref_size)
        loader = torch.utils.data.DataLoader(
            reference, batch_size=args.sample_size, num_workers=args.num_workers,
            generator=torch.Generator().manual_seed(0),
        )
        fid = Evaluator("generation", device=device)
        fid.prepare_fid_reference(
            loader, args.ref_batch or default_ref_batch(ref_dataset, ref_size),
            dataset=ref_dataset, image_size=ref_size,
        )

    # Optimizers, optional hooks and trainer
    trainer = schedulers = hooks = None
    if args.train:
        optimizers = create_optimizer(args, unwrap_model(model))
        if args.hook and dist_util.is_main_process():
            probe = None
            if args.task == "classification" and set(args.hooks) & {"prediction_ema", "risk_decomposition", "secant"}:
                source = bundle["val_loader"] or bundle["test_loader"]
                if source is not None:
                    size = args.protocol.get("prediction_windows", {}).get("eval_samples", args.probe_size)
                    sample = [source.dataset[i] for i in range(min(size, len(source.dataset)))]
                    x, y = zip(*sample)
                    probe = torch.stack(x).to(device), torch.as_tensor(y, dtype=torch.long, device=device)
            hook_state = checkpoint.get("hook_state") if checkpoint else None
            if checkpoint and checkpoint.get("step", 0) > 0 and hook_state is None:
                if set(args.hooks) & {"tracking", "potential", "spectrum", "prediction_ema", "risk_decomposition"}:
                    raise ValueError("Cannot enable full-history hooks in the middle of an untraced run")
            hooks = TrainingHooks(args, model, ema_bank, log, probe, hook_state)

        trainer = Trainer(args, device, model, ema_bank, optimizers, bundle["train_loader"],
                          criterion=criterion, hooks=hooks)
        schedulers = build_schedulers(args, optimizers, len(trainer))

        # Resume optimizer and scheduler states
        if checkpoint:
            if len(checkpoint["rng_states"]) != args.world_size:
                raise ValueError("Resume with original world size")
            for optimizer, state in zip(optimizers, checkpoint["optimizers"], strict=True):
                optimizer.load_state_dict(state)
            for scheduler, state in zip(schedulers, checkpoint["schedulers"], strict=True):
                scheduler.load_state_dict(state)
                if getattr(args, "relative_lr_fork", False):
                    scheduler.base_lrs = [args.lr] * len(scheduler.base_lrs)
                scheduler.refresh_lr()
            trainer.scaler.load_state_dict(checkpoint["scaler"])
            trainer.step = checkpoint.get("step", checkpoint["epoch"] * len(trainer))
        for optimizer in optimizers:
            if hasattr(optimizer, "sync_lr"):
                optimizer.sync_lr()

    dist_util.mark_step(device)
    dist_util.dist_barrier()
    return dict(
        **bundle, device=device, model=model, emas=ema_bank, predictors=predictors,
        flow=flow, criterion=criterion, checkpoint=checkpoint, log=log, fid=fid,
        trainer=trainer, schedulers=schedulers, hooks=hooks,
        best_metrics={} if not checkpoint or fork_path else checkpoint.get("best_metrics", {}).copy(),
        examples_or_tokens=checkpoint.get("examples_or_tokens", 0) if checkpoint else 0,
    )


def train(args, ctx):
    trainer = ctx["trainer"]
    checkpoint = ctx["checkpoint"]
    log = ctx["log"]
    step_budget = args.total_steps is not None or args.total_tokens is not None
    epoch, start_batch = 1, 0
    resume_rng = hidden = None

    if checkpoint:
        complete = checkpoint.get("epoch_complete", True)
        epoch = checkpoint["epoch"] + int(complete)
        start_batch = 0 if complete else checkpoint["epoch_step"]
        rank = dist.get_rank() if args.parallel else 0
        resume_rng = checkpoint["rng_states"][rank]
        if not complete:
            rank_hidden = resume_rng.get("hidden", checkpoint.get("hidden"))
            if rank_hidden is not None:
                hidden = tuple(state.to(ctx["device"]) for state in rank_hidden)
    elif getattr(args, "save_initial", False):
        save_training_checkpoint(args, ctx, 0, 0, True, numbered=True)

    eval_steps = set(args.eval_steps or [])
    checkpoint_steps = set(args.checkpoint_steps or [])
    eval_epochs = set(args.protocol.get("prefix_eval_epochs", []))
    checkpoint_epochs = set(args.checkpoint_epochs or [])
    last_eval = -1
    final = False

    while (trainer.step < args.planned_steps if step_budget else epoch <= args.total_epoch):
        if ctx["sampler"] is not None:
            ctx["sampler"].set_epoch(epoch - 1)
        if resume_rng:
            restore_rng(resume_rng, ctx["device"], ctx["train_loader"])
        trainer.set_epoch(epoch, skip_batches=start_batch * args.grad_accumulation, hidden=hidden)
        # Restore training RNG after deterministic data replay.
        if resume_rng:
            restore_rng(resume_rng, ctx["device"], ctx["train_loader"])
            resume_rng = None
        hidden = None

        is_xla = ctx["device"].type == "xla"
        with tqdm(total=len(trainer), initial=start_batch, desc=f"Epoch {epoch}",
                  disable=not dist_util.is_main_process()) as bar:
            trainer.pbar = bar
            for batch in range(start_batch, len(trainer)):
                will_log = (
                    (not is_xla)
                    or ((trainer.step + 1) % args.log_every == 0)
                    or (batch + 1 == len(trainer))
                )
                loss = trainer.train_step(batch, sync_metrics=will_log)
                if trainer.did_step:
                    for scheduler in ctx["schedulers"]:
                        scheduler.step()
                    for opt in trainer.optimizers:
                        if hasattr(opt, "sync_lr"):
                            opt.sync_lr()

                # Aggregate training statistics across ranks.
                if is_xla and not will_log and trainer.did_step:
                    total_loss = 0.0
                    count = float(trainer.last_count * getattr(args, "world_size", 1))
                    metric = 0.0
                elif args.parallel:
                    totals = torch.tensor(
                        [loss * trainer.last_count, trainer.last_count, trainer.last_metric_sum],
                        device="cpu", dtype=torch.float64,
                    )
                    dist.all_reduce(totals, group=dist_util.host_group())
                    total_loss, count, metric = totals.tolist()
                else:
                    total_loss = float(loss * trainer.last_count)
                    count = float(trainer.last_count)
                    metric = float(trainer.last_metric_sum)
                ctx["examples_or_tokens"] += int(count)
                step = trainer.step

                if log and (step % args.log_every == 0 or not trainer.did_step):
                    row = dict(
                        step=step, epoch=epoch, epoch_step=batch + 1, successful=trainer.did_step,
                        loss=total_loss / count, lr=trainer.last_lr, count=int(count),
                        examples_or_tokens=ctx["examples_or_tokens"],
                    )
                    if args.task == "classification":
                        row["top1"] = 100 * metric / count
                    elif args.task == "language":
                        row["nll"] = metric / count
                    log.append("train", **row)
                    if trainer.did_step:
                        for ema in ctx["emas"]:
                            if ema.method not in ("constant", "calibrated_constant"):
                                log.append("ema", step=step, method=ema.name, beta=ema.beta,
                                           clock=ema.clock, lr_max=ema.lr_max)

                # Evaluation and checkpoint intervals
                complete = batch + 1 == len(trainer)
                final = step >= args.planned_steps if step_budget else complete and epoch == args.total_epoch
                due_eval = args.eval and (
                    final or (trainer.did_step and step in eval_steps)
                    or (complete and (epoch in eval_epochs or args.eval_every > 0 and epoch % args.eval_every == 0))
                )
                due_save = (
                    final or (trainer.did_step and step in checkpoint_steps)
                    or (complete and (epoch in checkpoint_epochs or args.save_every > 0 and epoch % args.save_every == 0))
                )
                best = []
                if due_eval and step != last_eval:
                    best = evaluate_run(args, ctx, epoch, step, is_final=final)
                    last_eval = step
                if args.task == "generation" and complete and args.sample_freq > 0 and epoch % args.sample_freq == 0:
                    preview(args, ctx, step)
                    dist_util.dist_barrier()

                # All ranks participate in checkpoint collection.
                flag = [bool(best)]
                if args.parallel and due_eval:
                    dist.broadcast_object_list(flag, src=0, group=dist_util.host_group())
                if due_save or flag[0]:
                    save_training_checkpoint(args, ctx, epoch, batch + 1, complete, numbered=due_save, names=best)
                elif log and (complete or trainer.did_step and step % args.flush_every == 0):
                    log.flush()
                if final:
                    break

        start_batch = 0
        epoch += 1
        if final:
            break

    if log:
        log.flush()


def run(args):
    try:
        ctx = init(args)
        if args.train:
            train(args, ctx)
        elif args.eval:
            checkpoint = ctx["checkpoint"]
            evaluate_run(args, ctx, checkpoint["epoch"], checkpoint.get("step", 0),
                         cfg_scales=[args.cfg_scale], is_final=True)
        dist_util.dist_barrier()
        return {"logdir": args.logdir, "unused": ctx.get("unused"), "N": ctx["N"]}
    finally:
        dist_util.cleanup_dist()


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    options = parse_args(argv)

    if options.config:
        config = load_config(options.config)
        runs = list(iter_cases(
            config, case=options.case, seed=options.seed,
            world_size=int(os.environ.get("WORLD_SIZE", "1")),
            include_disabled=options.include_disabled,
        ))
        if options.list_cases:
            for record in runs:
                print(f"{record['case']} seed={record['params']['seed']} enabled={record['enabled']}")
            print(f"Total: {len(runs)}")
            return
        if not runs:
            raise ValueError("No enabled matching YAML runs")

        for record in runs:
            if record["runner"] == "fork":
                relative_lr(options, record, argv, run)
                continue
            if record["runner"] not in ("train", "replace_one"):
                raise NotImplementedError(f"{record['runner']} has not been migrated to the training entry point")
            args = merge_args(options, record["params"], argv)
            args.case = record["case"]
            args.seed = record["params"]["seed"]
            args = resolve_args(args, record["protocol"])
            if record["runner"] == "replace_one":
                replace_one(args, run)
            else:
                run(args)
        return

    if options.resume:
        path = checkpoint_run_directory(options.resume) / "config.yaml"
        saved = yaml.safe_load(path.read_text())
        checkpoint_key = options.checkpoint_key
        options = merge_args(options, saved, argv)
        options.checkpoint_key = checkpoint_key
    run(resolve_args(options))


if __name__ == "__main__":
    main()
