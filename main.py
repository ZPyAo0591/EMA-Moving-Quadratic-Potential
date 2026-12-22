import argparse
import csv
import os
from datetime import timedelta
from pathlib import Path

import torch
import torch.distributed as dist
import yaml
from torch.nn.parallel import DistributedDataParallel as DDP
from torch.utils.data import DataLoader, DistributedSampler
from tqdm import tqdm

from datasets.data_loader import ReferenceImages, load_dataset
from evaluations.evaluator import Evaluator
from models.factory import MODEL_CONSTRUCTORS, TASK_MODELS
from optimizers.optimizer import create_optimizer
from optimizers.scheduler import build_schedulers
from tools import dist_util
from tools.ema import EMA
from tools.flow_matching import FlowMatching
from tools.losses import Loss
from tools.trainer import Trainer
from tools.utils import (capture_rng, generate_logdir, load_checkpoint, restore_rng, save_checkpoint,
                         save_samples, set_random_seed, str2bool, unwrap_model, write_metrics)


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description="Train and evaluate classification, generation, and language models")

    # Training and evaluation modes
    parser.add_argument("--train", type=str2bool, default=True, help="Enable training")
    parser.add_argument("--eval", type=str2bool, default=True, help="Evaluate on the validation and test splits")

    # Task
    parser.add_argument("--task", type=str, default="classification", choices=["classification", "generation", "language"], help="Training task")

    # Dataset
    parser.add_argument("--dataset", type=str, default="cifar10", choices=["mnist", "cifar10", "cifar100", "ptb", "text"], help="Dataset to train on")
    parser.add_argument("--data_dir", type=str, default="./data", help="Path to the dataset directory")
    parser.add_argument("--val_size", type=int, default=5000, help="Validation set size for image datasets")
    parser.add_argument("--augmentation", type=str, default="standard", choices=["standard", "none"], help="Data augmentation")
    parser.add_argument("--seed", type=int, default=0, help="Random seed")

    # Model architecture
    parser.add_argument("--model", type=str, choices=MODEL_CONSTRUCTORS, default="resnet18", help="Model architecture")

    # Image models
    parser.add_argument("--in_chans", type=int, default=3, help="Number of input channels")
    parser.add_argument("--image_size", type=int, default=32, help="Image size")
    parser.add_argument("--num_classes", type=int, default=10, help="Number of image classes")

    # ViT and DiT
    parser.add_argument("--patch_size", type=int, default=4, help="Patch size for ViT and DiT")

    # DiT (custom architecture)
    parser.add_argument("--hidden_size", type=int, default=192, help="Custom DiT hidden size")
    parser.add_argument("--depth", type=int, default=6, help="Custom DiT depth")
    parser.add_argument("--num_heads", type=int, default=3, help="Custom DiT attention heads")

    # DiT timestep
    parser.add_argument("--time_scale", type=float, default=1000.0, help="DiT timestep scale")

    # Conditional generation (UNet and DiT)
    parser.add_argument("--class_cond", default=False, type=str2bool, help="Set class_cond to enable class-conditional generation.")
    parser.add_argument("--drop_label_prob", type=float, default=0.1, help="Label dropout probability for classifier-free guidance")

    # Language models (LSTM)
    parser.add_argument("--ntoken", type=int, default=None, help="Vocabulary size (None uses the dataset vocabulary)")

    # LSTM (custom architecture)
    parser.add_argument("--ninp", type=int, default=200, help="Custom LSTM embedding size")
    parser.add_argument("--nhid", type=int, default=200, help="Custom LSTM hidden size")
    parser.add_argument("--nlayers", type=int, default=2, help="Custom LSTM layers")

    # LSTM (regularization and training)
    parser.add_argument("--dropout", type=float, default=None, help="LSTM dropout (None uses the model default)")
    parser.add_argument("--tie_weights", type=str2bool, default=False, help="Tie LSTM embedding and decoder weights")
    parser.add_argument("--bptt", type=int, default=35, help="Tokens per truncated backpropagation window")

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
    parser.add_argument("--ema_decay", type=float, default=0.999, help="EMA decay for the model weights")
    parser.add_argument("--no_ema", action="store_true", default=False, help="Disable the EMA model")

    # Flow Matching sampling
    parser.add_argument("--solver", choices=["euler", "rk4", "dopri5"], default="euler", help="ODE solver for image sampling")
    parser.add_argument("--sample_size", type=int, default=16, help="Images per preview grid or FID sampling batch")
    parser.add_argument("--sample_steps", type=int, default=20, help="Number of fixed ODE integration steps")
    parser.add_argument("--sample_freq", type=int, default=0, help="Save generation previews every N epochs")

    # Evaluation, logging, and checkpoints
    parser.add_argument("--eval_every", type=int, default=1, help="Evaluate validation loss every N epochs")
    parser.add_argument("--gen_eval_every", type=int, default=0, help="Evaluate FID every N training epochs (0 disables it)")
    parser.add_argument("--num_samples", type=int, default=50_000, help="Number of generated images for FID")
    parser.add_argument("--logdir", default="./logs", help="Root directory for run logs")
    parser.add_argument("--resume", default=None, help="Checkpoint for resuming training or evaluation")
    parser.add_argument("--save_every", type=int, default=0, help="Keep numbered checkpoints every N epochs")

    return parser.parse_args(argv)


def build_dataset(args, device):
    args.split_seed = args.seed
    args.probe_size = 0
    args.input_size = args.image_size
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
    if args.task == "language" and args.ntoken is None:
        args.ntoken = num_classes
    if args.task != "language":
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
            options = dict(image_size=args.image_size, in_channels=args.in_chans, patch_size=args.patch_size,
                           num_classes=args.num_classes if args.class_cond else 1, time_scale=args.time_scale,
                           class_dropout_prob=args.drop_label_prob if args.class_cond else 0.0)
            if args.model == "dit":
                options.update(hidden_size=args.hidden_size, depth=args.depth, num_heads=args.num_heads)
            model = constructor(**options)
    elif args.task == "language":
        if args.model == "lstm":
            model = constructor(ntoken=args.ntoken, ninp=args.ninp, nhid=args.nhid, nlayers=args.nlayers,
                                dropout=0.2 if args.dropout is None else args.dropout, tie_weights=args.tie_weights)
        else:
            options = dict(ntoken=args.ntoken, tie_weights=args.tie_weights)
            if args.dropout is not None:
                options["dropout"] = args.dropout
            model = constructor(**options)
    return model


@torch.no_grad()
def eval(args, loader=None, fid=False, **kwargs):
    model, ema_model, device, criterion, flow_matching = (
        kwargs["model"], kwargs["ema_model"], kwargs["device"], kwargs["criterion"], kwargs["flow_matching"])
    model = ema_model.ema_model if ema_model is not None else unwrap_model(model)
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

    evaluator = Evaluator(args.task) if args.task != "generation" else None
    hidden, loss_sum, count = None, 0.0, 0
    generator = torch.Generator(device=device).manual_seed(args.seed + 1)
    for inputs, targets in loader:
        inputs = inputs.to(device, non_blocking=True)
        if args.task == "generation":
            t = torch.rand(inputs.size(0), device=device, generator=generator)
            noise = torch.randn(inputs.shape, device=device, dtype=inputs.dtype, generator=generator)
            model_kwargs = {"y": targets.to(device)} if args.class_cond else {}
            loss = flow_matching.training_losses(model, inputs, t=t, noise=noise, model_kwargs=model_kwargs, criterion=criterion)["loss"]
            loss_sum += loss.item() * inputs.size(0)
            count += inputs.size(0)
        else:
            output, target, hidden = criterion.get_output_and_target(model, inputs, targets, hidden)
            if args.task == "classification":
                evaluator.update_classification(output, target)
            else:
                evaluator.update_language(torch.nn.functional.cross_entropy(output, target), num_tokens=target.numel())

    if args.task == "generation":
        return {"loss": loss_sum / count}
    metrics = evaluator.compute()
    if args.task == "classification":
        metrics["top1"] *= 100
    return metrics


def train(args, **kwargs):
    model, ema_model, checkpoint, train_loader, sampler, optimizers, schedulers, trainer, device = (
        kwargs["model"], kwargs["ema_model"], kwargs["checkpoint"], kwargs["train_loader"], kwargs["sampler"],
        kwargs["optimizers"], kwargs["schedulers"], kwargs["trainer"], kwargs["device"])
    logdir = Path(args.logdir)
    rank = dist.get_rank() if args.parallel else 0
    metric_name = {"classification": "top1", "language": "perplexity", "generation": "fid"}[args.task]
    metric_key = f"metric ({metric_name})"
    start_epoch, step, rows = 1, 0, []
    if checkpoint is not None:
        start_epoch, step = checkpoint["epoch"] + 1, checkpoint["step"]
        restore_rng(checkpoint["rng_states"][rank], device, train_loader)
        if dist_util.is_main_process() and (logdir / "metrics.csv").exists():
            with open(logdir / "metrics.csv", newline="", encoding="utf-8") as f:
                rows = [row for row in csv.DictReader(f) if int(row["epoch"]) < start_epoch]
    assert start_epoch <= args.total_epoch, "Increase --total_epoch to continue training"

    for epoch in range(start_epoch, args.total_epoch + 1):
        if sampler is not None:
            sampler.set_epoch(epoch - 1)
        trainer.set_epoch()
        total_loss, total_count = 0.0, 0
        with tqdm(total=len(trainer), desc=f"Epoch {epoch}/{args.total_epoch}", disable=not dist_util.is_main_process()) as pbar:
            trainer.pbar = pbar
            for batch_step in range(len(trainer)):
                loss = trainer.train_step(batch_step)
                total_loss += loss * trainer.last_count
                total_count += trainer.last_count
                if trainer.did_step:
                    for scheduler in schedulers:
                        scheduler.step()
                    step += 1

        totals = torch.tensor([total_loss, total_count], dtype=torch.float64, device=device)
        if args.parallel:
            dist.all_reduce(totals)
        final = epoch == args.total_epoch
        save = final or (args.save_every > 0 and epoch % args.save_every == 0)

        if dist_util.is_main_process():
            train_loss = (totals[0] / totals[1]).item()
            row = {"epoch": epoch, "step": step, "train_loss": train_loss, "val_loss": None, metric_key: None}
            if args.eval:
                if kwargs["val_loader"] is not None and (final or args.eval_every > 0 and epoch % args.eval_every == 0):
                    metrics = eval(args, loader=kwargs["val_loader"], **kwargs)
                    row["val_loss"], row[metric_key] = metrics["loss"], metrics.get(metric_name)
                if kwargs["fid_evaluator"] is not None and args.gen_eval_every > 0 and epoch % args.gen_eval_every == 0:
                    row[metric_key] = eval(args, fid=True, **kwargs)["fid"]
                if final:
                    metrics = eval(args, loader=kwargs["test_loader"], **kwargs)
                    test_row = dict(epoch=epoch, step=step, test_loss=metrics["loss"])
                    if metric_name != "fid":
                        test_row[metric_key] = metrics[metric_name]
                    write_metrics(logdir / "test_metrics.csv", [test_row])
                    print("Test:", test_row)
            rows.append(row)
            write_metrics(logdir / "metrics.csv", rows)
            print(row)

            if args.task == "generation" and args.sample_freq > 0 and epoch % args.sample_freq == 0:
                predictors = [("online", None, unwrap_model(model))]
                if ema_model is not None:
                    predictors.append(("ema", ema_model.decay, ema_model.ema_model))
                save_samples(args, predictors, (args.in_chans, args.image_size, args.image_size), epoch, device, logdir,
                             num_classes=args.num_classes if args.class_cond else None)

        # Wait for rank-zero evaluation before collecting the checkpoint RNG states.
        if kwargs["fid_group"] is not None:
            dist.barrier(group=kwargs["fid_group"])
        else:
            dist_util.dist_barrier()

        if save:
            rank_rng = capture_rng(device, train_loader)
            rng_states = [rank_rng]
            if args.parallel:
                rng_states = [None] * dist.get_world_size() if dist_util.is_main_process() else None
                dist.gather_object(rank_rng, rng_states, dst=0)
            if dist_util.is_main_process():
                state = dict(epoch=epoch, step=step, model=unwrap_model(model).state_dict(),
                             ema=ema_model.state_dict() if ema_model is not None else None,
                             optimizers=[optimizer.state_dict() for optimizer in optimizers],
                             schedulers=[scheduler.state_dict() for scheduler in schedulers],
                             scaler=trainer.scaler.state_dict(), rng_states=rng_states)
                save_checkpoint(args, epoch, state)
            dist_util.dist_barrier()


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

    ema_model = EMA(model, args.ema_decay) if dist_util.is_main_process() and not args.no_ema else None
    if ema_model is not None and checkpoint is not None and checkpoint["ema"] is not None:
        ema_model.load_state_dict(checkpoint["ema"])
    flow_matching = FlowMatching() if args.task == "generation" else None
    criterion = Loss(args.loss, args.label_smoothing, task=args.task, flow_matching=flow_matching, class_cond=args.class_cond)

    args.world_size = dist.get_world_size() if args.parallel else 1
    args.flow_time_direction = "data_to_noise" if flow_matching is not None else None
    if args.resume:
        args.logdir = str(Path(args.resume).resolve().parent.parent)
    else:
        generate_logdir(args)
    precision = args.precision
    args.precision = torch.float16 if precision == "fp16" else torch.bfloat16

    optimizers, schedulers, trainer = None, None, None
    if args.train:
        optimizers = create_optimizer(args, unwrap_model(model))
        trainer = Trainer(args, device, model, ema_model, optimizers, train_loader, criterion=criterion)
        schedulers = build_schedulers(args, optimizers, steps_per_epoch=len(trainer))
        if checkpoint is not None:
            assert len(checkpoint["rng_states"]) == args.world_size, "Resume with the original world size"
            for optimizer, state in zip(optimizers, checkpoint["optimizers"], strict=True):
                optimizer.load_state_dict(state)
            for scheduler, state in zip(schedulers, checkpoint["schedulers"], strict=True):
                scheduler.load_state_dict(state)
                scheduler.refresh_lr()
            trainer.scaler.load_state_dict(checkpoint["scaler"])

    fid_enabled = args.task == "generation" and args.eval and (not args.train or args.gen_eval_every > 0)
    fid_group = dist.new_group(timeout=timedelta(hours=2)) if args.parallel and fid_enabled else None
    fid_evaluator = None
    if dist_util.is_main_process() and fid_enabled:
        fid_evaluator = Evaluator("generation", device=device)
        reference = ReferenceImages(args.dataset, args.data_dir, "train", image_size=args.image_size)
        for images in DataLoader(reference, batch_size=args.batch_size, num_workers=args.num_workers):
            fid_evaluator.update_fid(images, real=True)
    if fid_group is not None:
        dist.barrier(group=fid_group)

    if args.resume and args.train and dist_util.is_main_process():
        with open(Path(args.logdir) / "config.yaml", "w", encoding="utf-8") as f:
            yaml.safe_dump(dict(vars(args), precision=precision), f, sort_keys=False)

    return dict(device=device, model=model, ema_model=ema_model, checkpoint=checkpoint, criterion=criterion,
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
            checkpoint = init_params["checkpoint"]
            metric_name = {"classification": "top1", "language": "perplexity", "generation": "fid"}[args.task]
            row = dict(epoch=checkpoint["epoch"], step=checkpoint["step"])
            if init_params["val_loader"] is not None:
                metrics = eval(args, loader=init_params["val_loader"], **init_params)
                row["val_loss"] = metrics["loss"]
                if metric_name != "fid":
                    row[f"val_metric ({metric_name})"] = metrics[metric_name]
            metrics = eval(args, loader=init_params["test_loader"], **init_params)
            row["test_loss"] = metrics["loss"]
            if init_params["fid_evaluator"] is not None:
                row["metric (fid)"] = eval(args, fid=True, **init_params)["fid"]
            else:
                row[f"test_metric ({metric_name})"] = metrics[metric_name]
            write_metrics(Path(args.logdir) / "eval_metrics.csv", [row])
            print(row)
        dist_util.dist_barrier()
    finally:
        dist_util.cleanup_dist()


if __name__ == "__main__":
    main()
