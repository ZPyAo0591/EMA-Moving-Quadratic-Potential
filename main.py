import argparse
import os
from datetime import timedelta
from pathlib import Path

import torch
import torch.distributed as dist
from torch.nn.parallel import DistributedDataParallel as DDP
from torch.utils.data import DataLoader, DistributedSampler
from tqdm import tqdm

from datasets.data_loader import ReferenceImages, load_dataset
from evaluations.evaluator import Evaluator
from evaluations.fid_cache import default_ref_batch
from models.factory import MODEL_CONSTRUCTORS, TASK_MODELS
from optimizers.optimizer import create_optimizer
from optimizers.scheduler import build_schedulers
from tools import dist_util
from tools.ema import EMA
from tools.flow_matching import FlowMatching
from tools.losses import Loss
from tools.trainer import Trainer
from tools.utils import (eval_metrics, generate_logdir, load_checkpoint, metrics_row, read_metrics,
                         resume_training, save_checkpoints, save_config, save_samples, set_random_seed, str2bool,
                         unwrap_model, update_best_metrics, write_metrics)


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description="Train and evaluate classification, generation, and language models")

    # Training and evaluation modes
    parser.add_argument("--train", type=str2bool, default=True, help="Enable training")
    parser.add_argument("--eval", type=str2bool, default=True, help="Enable validation/test metrics or FID")

    # Task
    parser.add_argument("--task", type=str, default="classification", choices=["classification", "generation", "language"], help="Training task")

    # Dataset
    parser.add_argument("--dataset", type=str, default="cifar10", choices=["mnist", "cifar10", "cifar100", "ptb", "wikitext2", "wikitext103"], help="Dataset to train on")
    parser.add_argument("--data_dir", type=str, default="./data", help="Path to the dataset directory")
    parser.add_argument("--augmentation", type=str, default="standard", choices=["standard", "none"], help="Data augmentation")
    parser.add_argument("--seed", type=int, default=0, help="Random seed")

    # Model architecture
    parser.add_argument("--model", type=str, choices=[name for name in MODEL_CONSTRUCTORS if name not in ("dit", "lstm", "gpt2")], default="resnet18", help="Model architecture")

    # Image models
    parser.add_argument("--in_chans", type=int, default=3, help="Number of input channels")
    parser.add_argument("--image_size", type=int, default=32, help="Image size")
    parser.add_argument("--num_classes", type=int, default=10, help="Number of image classes")

    # ViT and DiT
    parser.add_argument("--patch_size", type=int, default=None, help="Patch size (default: 2 for DiT, 4 for ViT)")

    # Conditional generation (UNet and DiT)
    parser.add_argument("--class_cond", default=False, type=str2bool, help="Set class_cond to enable class-conditional generation.")
    parser.add_argument("--drop_label_prob", type=float, default=0.1, help="Label dropout probability for classifier-free guidance")

    # Language models (LSTM and GPT-2)
    parser.add_argument("--dropout", type=float, default=None, help="Language model dropout (None uses the model default)")
    parser.add_argument("--tie_weights", type=str2bool, default=False, help="Tie language model embedding and output head weights")
    parser.add_argument("--bptt", type=int, default=35, help="Tokens per truncated backpropagation window")
    parser.add_argument("--block_size", type=int, default=1024, help="Maximum context length for GPT-2")

    # Loss function
    parser.add_argument("--loss", choices=["cross_entropy", "mse"], default="cross_entropy", help="Training loss")
    parser.add_argument("--label_smoothing", type=float, default=0.0, help="Cross-entropy label smoothing")

    # Optimizer
    parser.add_argument("--optim", choices=["sgd", "signsgd", "adam", "adamw", "muon"], default="adamw", help="Optimizer used for training")
    parser.add_argument("--lr", type=float, default=1e-3, help="Learning rate")
    parser.add_argument("--weight_decay", type=float, default=0.0, help="Optimizer weight decay")
    parser.add_argument("--momentum", type=float, default=0.9, help="Momentum for SGD or Muon (use 0 for SignSGD)")
    parser.add_argument("--betas", type=float, nargs=2, default=(0.9, 0.999), help="Adam and AdamW beta values")
    parser.add_argument("--eps", type=float, default=1e-8, help="Optimizer epsilon")

    # Learning-rate schedule
    parser.add_argument("--scheduler", choices=["cosine", "step", "constant"], default="cosine", help="Learning-rate schedule")
    parser.add_argument("--warmup_steps", type=int, default=0, help="Optimizer updates used for warmup")
    parser.add_argument("--final_lr", type=float, default=0.0, help="Final learning rate for cosine decay")
    parser.add_argument("--decay_epoch", type=int, default=50, help="Step-decay interval in epochs after warmup")
    parser.add_argument("--lr_gamma", type=float, default=0.1, help="Multiplicative step-decay factor")

    # Training and EMA
    parser.add_argument("--total_epoch", type=int, default=20, help="Total number of epochs")
    parser.add_argument("--batch_size", type=int, default=128, help="Images per rank or total token streams for language training")
    parser.add_argument("--num_workers", type=int, default=2, help="Image DataLoader worker count")
    parser.add_argument("--parallel", type=str2bool, default=False, help="Use distributed training with torchrun")
    parser.add_argument("--amp", type=str2bool, default=False, help="Use automatic mixed precision")
    parser.add_argument("--precision", choices=["fp16", "bf16"], default="fp16", help="AMP compute dtype")
    parser.add_argument("--grad_accumulation", type=int, default=1, help="Micro-batches per optimizer update")
    parser.add_argument("--grad_clip", type=float, default=None, help="Maximum gradient norm")
    parser.add_argument("--ema_decay", type=float, nargs="*", default=[0.999], help="EMA decay rates (empty disables EMA)")

    # Flow Matching sampling
    parser.add_argument("--solver", choices=["euler", "rk4", "dopri5"], default="euler", help="ODE solver for image sampling")
    parser.add_argument("--sample_size", type=int, default=16, help="Images per preview grid or FID sampling batch")
    parser.add_argument("--sample_steps", type=int, default=20, help="Number of fixed ODE integration steps")
    parser.add_argument("--sample_freq", type=int, default=0, help="Save generation previews every N epochs")

    # Evaluation, logging, and checkpoints
    parser.add_argument("--eval_every", type=int, default=None, help="Evaluate every N epochs (0 disables periodic evaluation)")
    parser.add_argument("--num_samples", type=int, default=50_000, help="Number of generated images for FID")
    parser.add_argument("--ref_batch", type=str, default=None, help="FID reference NPZ cache (auto: dataset-specific path under ./reference_batches)")
    parser.add_argument("--logdir", default="./results", help="Root directory for run logs")
    parser.add_argument("--resume", default=None, help="Checkpoint for resuming training or evaluation")
    parser.add_argument("--save_every", type=int, default=0, help="Keep numbered checkpoints every N epochs")
    parser.add_argument("--save_best", type=str2bool, default=True, help="Save best classification and language checkpoints")

    args = parser.parse_args(argv)
    if args.patch_size is None:
        args.patch_size = 2 if args.model.startswith("dit_") else 4
    if args.model.startswith(("dit_", "vit_")) and (
            args.patch_size < 1 or args.image_size < 1 or args.image_size % args.patch_size):
        parser.error("--patch_size must be positive and divide --image_size")
    if args.eval_every is None:
        args.eval_every = 0 if args.task == "generation" else 1
    if args.task == "generation":
        args.save_best = False
        if args.ref_batch is None:
            args.ref_batch = default_ref_batch(args.dataset, args.image_size)
        if args.eval and (not args.train or args.eval_every > 0):
            if args.num_samples < 2 or args.sample_size < 1 or args.sample_steps < 1:
                parser.error("FID requires >=2 samples and positive sampling batch/steps")
    if min(args.eval_every, args.save_every, args.sample_freq) < 0:
        parser.error("Evaluation and saving intervals must be nonnegative")
    if any(not 0 <= decay < 1 for decay in args.ema_decay) or len(set(args.ema_decay)) != len(args.ema_decay):
        parser.error("--ema_decay requires distinct values in [0, 1)")
    return args


def build_dataset(args, device):
    if not dist_util.is_main_process():
        dist_util.dist_barrier()
    generator = torch.Generator().manual_seed(torch.initial_seed())
    train_loader, val_loader, test_loader, _, channels, image_size, num_classes = load_dataset(args, device, generator)
    if dist_util.is_main_process():
        dist_util.dist_barrier()

    sampler = None
    if args.parallel:
        if args.task == "language":
            world_size, rank = dist.get_world_size(), dist.get_rank()
            assert train_loader.tokens.size(1) % world_size == 0, "Language streams must be divisible by world size"
            train_loader.tokens = train_loader.tokens[:, rank::world_size].contiguous()
        else:
            sampler = DistributedSampler(train_loader.dataset, seed=args.seed)
            train_loader = DataLoader(train_loader.dataset, batch_size=args.batch_size, sampler=sampler,
                                      num_workers=args.num_workers, pin_memory=device.type == "cuda", generator=generator)
    if args.task == "language":
        args.ntoken = num_classes
    else:
        assert args.in_chans == channels, f"Dataset has {channels} channels; set --in_chans accordingly"
        if args.task == "generation" and args.class_cond:
            assert args.num_classes == num_classes, f"Dataset has {num_classes} classes; set --num_classes accordingly"
    return train_loader, val_loader, test_loader, sampler


def build_model(args):
    assert args.model in TASK_MODELS[args.task], f"{args.model} does not support {args.task}"
    constructor = MODEL_CONSTRUCTORS[args.model]
    if args.task == "classification":
        if args.model.startswith("vit_"):
            model = constructor(image_size=args.image_size, in_channels=args.in_chans, num_classes=args.num_classes, patch_size=args.patch_size)
        elif args.model in ("mlp", "lenet"):
            model = constructor(image_size=args.image_size, in_channels=args.in_chans, num_classes=args.num_classes)
        else:
            model = constructor(in_channels=args.in_chans, num_classes=args.num_classes)
    elif args.task == "generation":
        assert not args.class_cond or args.num_classes > 0
        assert 0.0 <= args.drop_label_prob <= 1.0
        if args.model.startswith("unet"):
            model = constructor(image_size=args.image_size, in_channels=args.in_chans, num_classes=args.num_classes if args.class_cond else 0,
                                drop_label_prob=args.drop_label_prob if args.class_cond else 0.0)
        else:
            model = constructor(image_size=args.image_size, in_channels=args.in_chans, patch_size=args.patch_size,
                                num_classes=args.num_classes if args.class_cond else 1,
                                class_dropout_prob=args.drop_label_prob if args.class_cond else 0.0)
    elif args.task == "language":
        options = dict(ntoken=args.ntoken, tie_weights=args.tie_weights)
        if args.dropout is not None:
            options["dropout"] = args.dropout
        if args.model.startswith("gpt2"):
            options["block_size"] = args.block_size
        model = constructor(**options)
    return model


@torch.no_grad()
def evaluate(args, predictor, loader=None, fid=False, **kwargs):
    model = predictor
    device, criterion, flow_matching = kwargs["device"], kwargs["criterion"], kwargs["flow_matching"]
    model.eval()

    if fid:
        evaluator = kwargs["fid_evaluator"]
        evaluator.reset()
        generator = torch.Generator(device=device).manual_seed(args.seed + 3)
        for start in range(0, args.num_samples, args.sample_size):
            size = min(args.sample_size, args.num_samples - start)
            noise = torch.randn((size, args.in_chans, args.image_size, args.image_size), device=device, generator=generator)
            model_kwargs = {"y": torch.randint(args.num_classes, (size,), device=device, generator=generator)} if args.class_cond else {}
            images = flow_matching.sample(model, noise, device, num_steps=args.sample_steps, solver=args.solver, **model_kwargs)
            evaluator.update_fid((images.clamp(-1, 1) + 1) / 2, real=False)
        return evaluator.compute()

    evaluator = Evaluator(args.task)
    hidden = None
    for inputs, targets in loader:
        inputs = inputs.to(device, non_blocking=True)
        output, target, hidden = criterion.get_output_and_target(model, inputs, targets, hidden)
        if args.task == "classification":
            evaluator.update_classification(output, target)
        else:
            evaluator.update_language(torch.nn.functional.cross_entropy(output, target), num_tokens=target.numel())

    metrics = evaluator.compute()
    if args.task == "classification":
        metrics["top1"] *= 100
    return metrics


def train(args, **kwargs):
    trainer, sampler, schedulers, device = (
        kwargs["trainer"], kwargs["sampler"], kwargs["schedulers"], kwargs["device"])
    start_epoch, rows, best_metrics = resume_training(args, **kwargs)
    assert start_epoch <= args.total_epoch, "Increase --total_epoch to continue training"

    for epoch in range(start_epoch, args.total_epoch + 1):
        if sampler is not None:
            sampler.set_epoch(epoch - 1)
        trainer.set_epoch()
        total_loss, total_count, total_metric = 0.0, 0, 0.0

        with tqdm(total=len(trainer), desc=f"Epoch {epoch}/{args.total_epoch}",
                  disable=not dist_util.is_main_process()) as pbar:
            trainer.pbar = pbar
            for batch_step in range(len(trainer)):
                loss = trainer.train_step(batch_step)
                total_loss += loss * trainer.last_count
                total_count += trainer.last_count
                total_metric += trainer.last_metric_sum
                if trainer.did_step:
                    for scheduler in schedulers:
                        scheduler.step()

        totals = torch.tensor([total_loss, total_count, total_metric],
                              dtype=torch.float64, device=device)
        if args.parallel:
            dist.all_reduce(totals)

        final = epoch == args.total_epoch
        periodic = final or (args.save_every > 0 and epoch % args.save_every == 0)
        evaluate_now = args.eval_every > 0 and epoch % args.eval_every == 0
        best_names = []

        if dist_util.is_main_process():
            logdir = Path(args.logdir)
            row = metrics_row(args.task, epoch, (totals[0] / totals[1]).item(), args.ema_decay)
            if args.task == "classification":
                row["train_metric (top1)"] = (100 * totals[2] / totals[1]).item()
            elif args.task == "language":
                row["train_metric (perplexity)"] = (totals[2] / totals[1]).exp().item()

            if args.eval:
                if args.task == "generation":
                    if kwargs["fid_evaluator"] is not None and evaluate_now:
                        eval_metrics(args, row, evaluate, fid=True, **kwargs)
                elif evaluate_now or final:
                    eval_metrics(args, row, evaluate, val=args.task == "language",
                                 test=args.task == "classification" or final, **kwargs)

            best_names = update_best_metrics(args, row, best_metrics, kwargs["predictors"])
            rows.append(row)
            write_metrics(logdir / "metrics.csv", rows)
            print(row)

            if args.task == "generation" and args.sample_freq > 0 and epoch % args.sample_freq == 0:
                save_samples(args, kwargs["predictors"], (args.in_chans, args.image_size, args.image_size),
                             epoch, kwargs["device"], logdir,
                             num_classes=args.num_classes if args.class_cond else None)

        # Every rank waits for evaluation and sampling before checkpoint collection.
        if kwargs["fid_group"] is not None:
            dist.barrier(group=kwargs["fid_group"])
        else:
            dist_util.dist_barrier()

        save_checkpoints(args, epoch, periodic, best_names, best_metrics, **kwargs)


def init(args):
    if args.parallel:
        dist_util.setup_dist()
        assert dist.is_initialized(), "Launch distributed training with torchrun"
    device = dist_util.dev()
    set_random_seed(args, args.seed)

    train_loader, val_loader, test_loader, sampler = build_dataset(args, device)
    model = build_model(args).to(device)
    checkpoint = load_checkpoint(args.resume) if args.resume else None
    if checkpoint is not None:
        model.load_state_dict(checkpoint["model"])
    if args.parallel:
        model = DDP(model, device_ids=[device.index] if device.type == "cuda" else None)

    if checkpoint is not None:
        assert isinstance(checkpoint["ema"], list), "Expected a multi-EMA checkpoint"
        assert [state["decay"] for state in checkpoint["ema"]] == args.ema_decay, "Resume with the original EMA decay rates and order"
    ema_models = [EMA(model, decay) for decay in args.ema_decay] if dist_util.is_main_process() else []
    if checkpoint is not None and dist_util.is_main_process():
        for ema, state in zip(ema_models, checkpoint["ema"], strict=True):
            ema.load_state_dict(state)

    predictors = [("online", None, unwrap_model(model))] + [("ema", ema.decay, ema.ema_model) for ema in ema_models]
    flow_matching = FlowMatching() if args.task == "generation" else None
    criterion = Loss(args.loss, args.label_smoothing, task=args.task, flow_matching=flow_matching, class_cond=args.class_cond)

    args.world_size = dist.get_world_size() if args.parallel else 1
    if args.resume:
        args.logdir = str(Path(args.resume).resolve().parent.parent)
    else:
        generate_logdir(args)
    precision = args.precision
    args.precision = torch.float16 if precision == "fp16" else torch.bfloat16

    optimizers, schedulers, trainer = None, None, None
    if args.train:
        optimizers = create_optimizer(args, unwrap_model(model))
        trainer = Trainer(args, device, model, ema_models, optimizers, train_loader, criterion=criterion)
        schedulers = build_schedulers(args, optimizers, steps_per_epoch=len(trainer))
        if checkpoint is not None:
            assert len(checkpoint["rng_states"]) == args.world_size, "Resume with the original world size"
            for optimizer, state in zip(optimizers, checkpoint["optimizers"], strict=True):
                optimizer.load_state_dict(state)
            for scheduler, state in zip(schedulers, checkpoint["schedulers"], strict=True):
                scheduler.load_state_dict(state)
                scheduler.refresh_lr()
            trainer.scaler.load_state_dict(checkpoint["scaler"])

    fid_enabled = args.task == "generation" and args.eval and (not args.train or args.eval_every > 0)
    fid_group = dist.new_group(timeout=timedelta(hours=2)) if args.parallel and fid_enabled else None
    fid_evaluator = None
    if dist_util.is_main_process() and fid_enabled:
        fid_evaluator = Evaluator("generation", device=device)
        reference = ReferenceImages(args.dataset, args.data_dir, "train", image_size=args.image_size)
        reference_loader = DataLoader(reference, batch_size=args.batch_size,
                                      num_workers=args.num_workers,
                                      generator=torch.Generator().manual_seed(0))
        fid_evaluator.prepare_fid_reference(reference_loader, args.ref_batch,
                                            dataset=args.dataset, image_size=args.image_size)
    if fid_group is not None:
        dist.barrier(group=fid_group)

    if args.resume and args.train and dist_util.is_main_process():
        save_config(args, precision=precision)

    return dict(device=device, model=model, ema_models=ema_models, predictors=predictors, checkpoint=checkpoint, criterion=criterion,
                flow_matching=flow_matching, train_loader=train_loader, val_loader=val_loader, test_loader=test_loader,
                sampler=sampler, optimizers=optimizers, schedulers=schedulers, trainer=trainer,
                fid_evaluator=fid_evaluator, fid_group=fid_group)


def main():
    args = parse_args()
    if not args.train:
        if int(os.environ.get("RANK", "0")) != 0:
            return
        assert args.eval and args.resume, "Evaluation requires --resume"
        args.parallel = False
    elif int(os.environ.get("WORLD_SIZE", "1")) > 1:
        assert args.parallel, "Use --parallel true with torchrun"

    try:
        init_params = init(args)
        if args.train:
            train(args, **init_params)
        elif args.eval:
            path = Path(args.logdir) / "metrics.csv"
            epoch = init_params["checkpoint"]["epoch"]
            rows = {int(row["epoch"]): row for row in read_metrics(path)}
            row = rows.setdefault(epoch, metrics_row(args.task, epoch, ema_decays=args.ema_decay))
            assert all(item.keys() == metrics_row(args.task, 0, ema_decays=args.ema_decay).keys()
                       for item in rows.values()), "CSV columns do not match the current experiment"

            eval_metrics(args, row, evaluate, val=args.task == "language", test=True,
                         fid=args.task == "generation", **init_params)
            write_metrics(path, [rows[epoch] for epoch in sorted(rows)])
            print(row)
        dist_util.dist_barrier()
    finally:
        dist_util.cleanup_dist()


if __name__ == "__main__":
    main()