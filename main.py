import argparse
import os
from datetime import timedelta
from pathlib import Path
from types import SimpleNamespace

import torch
import torch.distributed as dist
from torch.nn.parallel import DistributedDataParallel as DDP
from torch.utils.data import DataLoader, DistributedSampler
from tqdm import tqdm

from datasets.data_loader import IMAGE_DATASETS, LANGUAGE_DATASETS, ReferenceImages
from datasets.data_loader import build_dataset as load_dataset
from datasets.data_loader import resolve_augmentation
from evaluations.evaluator import Evaluator
from models.factory import TASK_MODELS, canonical_model_name
from models.factory import build_model as create_model
from models.generation.dit import DiT, LabelEmbedder
from optimizers.optimizer import create_optimizer
from optimizers.scheduler import build_schedulers
from tools import dist_util
from tools.ema import EMA
from tools.flow_matching import FlowMatching
from tools.losses import Loss
from tools.trainer import Trainer
from tools.utils import (
    generate_logdir, load_checkpoint, load_model_weights, save_checkpoint, save_samples,
    set_random_seed, str2bool, unwrap_model, write_metrics,
)


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description="Train and evaluate classification, generation, and language models")

    # Training and evaluation modes
    parser.add_argument("--train", type=str2bool, default=True, help="Enable training")
    parser.add_argument("--eval", type=str2bool, default=True, help="Evaluate on the validation and test splits")

    # Task & Dataset
    parser.add_argument("--task", choices=["classification", "generation", "language"], default="classification",
                        help="Select the training task")
    parser.add_argument("--dataset", choices=[*IMAGE_DATASETS, *LANGUAGE_DATASETS], required=True,
                        help="Dataset used for training and evaluation")
    parser.add_argument("--data_dir", default="./data", help="Path to the dataset directory")
    parser.add_argument("--val_size", type=int, default=5000, help="Images held out from the training split")
    parser.add_argument("--augmentation", choices=["standard", "none"],
                        help="Defaults to standard for classification and none for generation")
    parser.add_argument("--seed", type=int, default=0, help="Base seed for the split, sampling, and training")

    # Model
    parser.add_argument("--model", type=canonical_model_name,
                        choices=[name for names in TASK_MODELS.values() for name in names], required=True,
                        help="Model architecture")
    parser.add_argument("--model_channels", type=int, default=128, help="U-Net base width")
    parser.add_argument("--patch_size", type=int, default=4, help="Patch edge length for ViT and DiT")
    parser.add_argument("--dit_hidden_size", type=int, help="Width for the custom DiT")
    parser.add_argument("--dit_depth", type=int, help="Number of blocks in the custom DiT")
    parser.add_argument("--dit_num_heads", type=int, help="Attention heads in the custom DiT")

    # LSTM Settings
    parser.add_argument("--emsize", type=int, default=200, help="Token embedding width")
    parser.add_argument("--nhid", type=int, default=200, help="LSTM hidden-state width")
    parser.add_argument("--nlayers", type=int, default=2, help="Number of LSTM layers")
    parser.add_argument("--dropout", type=float, default=0.2, help="LSTM dropout")
    parser.add_argument("--tie_weights", action="store_true", help="Tie LSTM encoder and decoder weights")
    parser.add_argument("--bptt", type=int, default=35, help="Tokens per truncated backpropagation window")

    # Loss
    parser.add_argument("--loss", choices=["cross_entropy", "mse"], required=True, help="Loss function to use")
    parser.add_argument("--label_smoothing", type=float, default=0.0, help="Cross-entropy label smoothing")

    # Optimizer
    parser.add_argument("--optim", choices=["sgd", "signsgd", "adam", "adamw", "muon"], default="adamw",
                        help="Optimizer used for training")
    parser.add_argument("--lr", type=float, default=1e-3, help="Learning rate")
    parser.add_argument("--adamw_lr", type=float, default=3e-4, help="AdamW group learning rate with Muon")
    parser.add_argument("--weight_decay", type=float, default=0.0, help="Optimizer weight decay")
    parser.add_argument("--momentum", type=float, default=0.9, help="Momentum for SGD or Muon; use 0 for SignSGD")
    parser.add_argument("--betas", type=float, nargs=2, default=(0.9, 0.999), help="Adam and AdamW beta values")
    parser.add_argument("--eps", type=float, default=1e-8, help="Optimizer epsilon")

    # Learning Rate Schedule
    parser.add_argument("--scheduler", choices=["cosine", "step", "constant"], default="cosine",
                        help="Learning-rate schedule")
    parser.add_argument("--warmup_steps", type=int, default=0, help="Optimizer updates used for warmup")
    parser.add_argument("--min_lr_ratio", type=float, default=0.0, help="Minimum learning rate divided by initial LR")
    parser.add_argument("--decay_epoch", type=int, default=50, help="Step-decay interval in epochs after warmup")
    parser.add_argument("--lr_gamma", type=float, default=0.1, help="Multiplicative step-decay factor")

    # Training
    parser.add_argument("--total_epoch", type=int, default=20, help="Total number of epochs")
    parser.add_argument("--batch_size", "--batchsize", type=int, default=128,
                        help="Images per rank or total token streams for language training")
    parser.add_argument("--num_workers", type=int, default=2, help="Image DataLoader worker count")
    parser.add_argument("--parallel", type=str2bool, default=False, help="Use distributed training with torchrun")
    parser.add_argument("--amp", type=str2bool, default=False, help="Use automatic mixed precision")
    parser.add_argument("--precision", choices=["fp16", "bf16"], default="fp16", help="AMP compute dtype")
    parser.add_argument("--grad_accumulation", type=int, default=1, help="Micro-batches per optimizer update")
    parser.add_argument("--grad_clip", type=float, help="Maximum gradient norm")

    # EMA
    parser.add_argument("--ema_decay", type=float, default=0.999, help="EMA decay for the model weights")
    parser.add_argument("--no_ema", action="store_true", help="Disable the EMA model")

    # Flow Matching Sampling
    parser.add_argument("--class_cond", type=str2bool, default=False, help="Train DiT with class labels")
    parser.add_argument("--drop_label_prob", type=float, default=0.1, help="DiT label dropout during training")
    parser.add_argument("--solver", choices=["euler", "rk4", "dopri5"], default="euler", help="ODE solver for image sampling")
    parser.add_argument("--sample_size", type=int, default=16, help="Images per preview grid or FID sampling batch")
    parser.add_argument("--sample_steps", type=int, default=20, help="Number of fixed ODE integration steps")
    parser.add_argument("--sample_freq", type=int, default=0, help="Save generation previews every N epochs")

    # Evaluation, Logging & Checkpoints
    parser.add_argument("--eval_every", type=int, default=1, help="Evaluate validation loss every N epochs")
    parser.add_argument("--gen_eval_every", type=int, default=0, help="Evaluate FID every N training epochs; 0 disables it")
    parser.add_argument("--num_samples", type=int, default=50_000, help="Number of generated images for FID")
    parser.add_argument("--logdir", help="Root directory for run logs")
    parser.add_argument("--resume", "--checkpoint", help="Checkpoint for resuming training or evaluation")
    parser.add_argument("--save_every", type=int, default=0, help="Keep numbered checkpoints every N epochs")

    return parser.parse_args(argv)


def build_dataset(args, device, rank):
    if args.batch_size < 1:
        raise ValueError("Batch size must be positive")
    args.split_seed = args.seed
    args.probe_size = 0
    args.augmentation = resolve_augmentation(args, None)
    # Rank zero prepares the dataset before the other ranks open it.
    args.download = dist_util.is_main_process()
    if not args.download:
        dist_util.dist_barrier()
    generator = torch.Generator().manual_seed(torch.initial_seed())
    train_loader, val_loader, test_loader, _, channels, image_size, num_classes = (
        load_dataset(args, device, generator)
    )
    if args.download:
        dist_util.dist_barrier()

    sampler = None
    if args.parallel and args.train:
        if args.task == "language":
            world_size = dist.get_world_size()
            tokens = train_loader.tokens
            if tokens.size(1) % world_size:
                raise ValueError("The number of language streams must be divisible by WORLD_SIZE")
            train_loader.tokens = tokens[:, rank::world_size].contiguous()
        else:
            sampler = DistributedSampler(train_loader.dataset, seed=args.seed)
            train_loader = DataLoader(
                train_loader.dataset, batch_size=args.batch_size, sampler=sampler,
                num_workers=args.num_workers, pin_memory=device.type == "cuda", generator=generator,
            )
    return train_loader, val_loader, test_loader, sampler, (channels, image_size, image_size), num_classes


def build_model(args, image_shape, num_classes, device):
    channels, image_size, _ = image_shape
    model_args = SimpleNamespace(**vars(args))
    model_args.vit_patch_size = model_args.dit_patch_size = args.patch_size
    model = create_model(model_args, channels, num_classes, image_size)
    if args.class_cond:
        if args.task != "generation" or not isinstance(model, DiT):
            raise ValueError("Class-conditional generation requires DiT")
        width = model.y_embedder.embedding_table.embedding_dim
        model.y_embedder = LabelEmbedder(num_classes, width, args.drop_label_prob)
        torch.nn.init.normal_(model.y_embedder.embedding_table.weight, std=0.02)
    return model.to(device)


@torch.no_grad()
def eval(args, run, loader=None, *, fid_evaluator=None):
    model = run.ema_model.ema_model if run.ema_model is not None else unwrap_model(run.model)
    model.eval()
    if fid_evaluator is not None:
        fid_evaluator.reset()
        generator = torch.Generator(device=run.device).manual_seed(args.seed + 3)
        num_steps = 2 if args.solver == "dopri5" else args.sample_steps + 1
        for start in range(0, args.num_samples, args.sample_size):
            size = min(args.sample_size, args.num_samples - start)
            noise = torch.randn((size, *run.image_shape), device=run.device, generator=generator)
            kwargs = {}
            if args.class_cond:
                kwargs["y"] = torch.randint(run.num_classes, (size,), device=run.device, generator=generator)
            images = run.flow_matching.sample(
                model, noise, run.device, num_steps=num_steps, solver=args.solver, **kwargs,
            )
            fid_evaluator.update_fid(images.clamp(-1, 1).add(1).mul(0.5), real=False)
        return fid_evaluator.compute()

    evaluator = Evaluator(args.task) if args.task != "generation" else None
    hidden, loss_sum, count = None, 0.0, 0
    generator = torch.Generator(device=run.device).manual_seed(args.seed + 1)

    for inputs, targets in loader:
        inputs = inputs.to(run.device, non_blocking=True)
        if args.task == "generation":
            t = torch.rand(inputs.size(0), device=run.device, generator=generator)
            noise = torch.randn(inputs.shape, device=run.device, dtype=inputs.dtype, generator=generator)
            kwargs = {"y": targets.to(run.device)} if args.class_cond else {}
            loss = run.flow_matching.training_losses(
                model, inputs, t=t, noise=noise, model_kwargs=kwargs, criterion=run.criterion,
            )["loss"]
            loss_sum += loss.item() * inputs.size(0)
            count += inputs.size(0)
        else:
            output, target, hidden = run.criterion.get_output_and_target(model, inputs, targets, hidden)
            if args.task == "classification":
                evaluator.update_classification(output, target)
            else:
                loss = torch.nn.functional.cross_entropy(output, target)
                evaluator.update_language(loss, num_tokens=target.numel())

    if evaluator is None:
        return {"loss": loss_sum / count}
    metrics = evaluator.compute()
    if args.task == "classification":
        metrics["top1"] *= 100
    return metrics


def train(args, run, checkpoint):
    if min(args.total_epoch, args.grad_accumulation) < 1:
        raise ValueError("Epochs and gradient accumulation must be positive")
    optimizers = create_optimizer(args, unwrap_model(run.model))
    if len(optimizers) != 1:
        raise ValueError("The current Trainer takes one optimizer; the selected factory returned multiple.")
    optimizer, = optimizers
    trainer = Trainer(
        args, run.device, run.model, run.ema_model, optimizer, run.train_loader, criterion=run.criterion,
    )
    if not len(trainer):
        raise ValueError("The training loader is empty")
    scheduler, = build_schedulers(args, [optimizer], steps_per_epoch=len(trainer))

    start_epoch, step, rows = 1, 0, []
    if checkpoint is not None:
        if "optimizer" not in checkpoint:
            raise ValueError("Resume training from last.pt or an epoch training checkpoint")
        optimizer.load_state_dict(checkpoint["optimizer"])
        scheduler.load_state_dict(checkpoint["scheduler"])
        trainer.scaler.load_state_dict(checkpoint["scaler"])
        start_epoch, step = checkpoint["epoch"] + 1, checkpoint["step"]
        rows = list(checkpoint["metrics"])

    for epoch in range(start_epoch, args.total_epoch + 1):
        if run.sampler is not None:
            run.sampler.set_epoch(epoch - 1)
        trainer.set_epoch()

        total_loss = 0.0
        with tqdm(total=len(trainer), desc=f"Epoch {epoch}/{args.total_epoch}",
                  disable=not dist_util.is_main_process()) as pbar:
            trainer.pbar = pbar
            for batch_step in range(len(trainer)):
                total_loss += trainer.train_step(batch_step)
                if trainer.did_step:
                    scheduler.step()
                    step += 1

        mean_loss = torch.tensor(total_loss / len(trainer), device=run.device)
        if args.parallel:
            dist.all_reduce(mean_loss)
            mean_loss /= dist.get_world_size()

        if dist_util.is_main_process():
            row = dict(epoch=epoch, step=step, lr=optimizer.param_groups[0]["lr"])
            rows.append(dict(row, split="train", loss=mean_loss.item()))
            print(f"Epoch {epoch}/{args.total_epoch}  step={step}  loss={mean_loss.item():.6f}")

            final = epoch == args.total_epoch
            if args.eval:
                if run.val_loader is not None and (final or args.eval_every and epoch % args.eval_every == 0):
                    rows.append(dict(row, split="val", **eval(args, run, run.val_loader)))
                if final:
                    rows.append(dict(row, split="test", **eval(args, run, run.test_loader)))
                if run.fid_evaluator is not None and epoch % args.gen_eval_every == 0:
                    fid = eval(args, run, fid_evaluator=run.fid_evaluator)["fid"]
                    rows.append(dict(row, split="fid", fid=fid))
                    print(f"Epoch {epoch}/{args.total_epoch}  FID={fid:.4f}")

            if args.task == "generation" and args.sample_freq > 0 and epoch % args.sample_freq == 0:
                predictors = [("online", None, unwrap_model(run.model))]
                if run.ema_model is not None:
                    predictors.append(("ema", run.ema_model.decay, run.ema_model.ema_model))
                save_samples(
                    args, predictors, run.image_shape, epoch, run.device, run.logdir,
                    num_classes=run.num_classes if args.class_cond else None,
                )

            weights = dict(
                config=run.config, epoch=epoch, step=step, model=unwrap_model(run.model).state_dict(),
                ema=run.ema_model.state_dict() if run.ema_model is not None else None,
            )
            state = dict(weights, optimizer=optimizer.state_dict(), scheduler=scheduler.state_dict(),
                         scaler=trainer.scaler.state_dict(), metrics=rows)
            write_metrics(run.logdir / "metrics.csv", rows)
            save_checkpoint(run.logdir / "last.pt", state)
            if args.save_every and epoch % args.save_every == 0:
                save_checkpoint(run.logdir / f"epoch_{epoch:04d}.pt", state)
            if final:
                save_checkpoint(run.logdir / "weights.pt", weights)
        if run.fid_group is not None:
            dist.barrier(group=run.fid_group)
        else:
            dist_util.dist_barrier()


def init(args, checkpoint):
    fid_enabled = args.task == "generation" and args.eval and (not args.train or args.gen_eval_every > 0)
    if (fid_enabled or args.train and args.task == "generation" and args.sample_freq > 0) and (
        min(args.sample_size, args.sample_steps) < 1 or fid_enabled and args.num_samples < 2
    ):
        raise ValueError("Sampling needs positive batch size and step count, and FID needs at least two samples")

    world_size = int(os.environ.get("WORLD_SIZE", "1"))
    local_rank = int(os.environ.get("LOCAL_RANK", "0"))
    if args.train and args.parallel and world_size == 1:
        raise ValueError("Launch distributed training with torchrun")
    args.parallel = args.train and world_size > 1
    device = dist_util.dev()
    if args.parallel:
        if device.type == "cuda":
            dist_util.setup_dist()
        else:
            dist.init_process_group(backend="gloo")
    rank = dist.get_rank() if args.parallel else 0
    set_random_seed(args, args.seed)

    train_loader, val_loader, test_loader, sampler, image_shape, num_classes = build_dataset(args, device, rank)
    model = build_model(args, image_shape, num_classes, device)
    if checkpoint is not None:
        config = checkpoint.get("config", {})
        if args.task == "generation" and config.get("flow_time_direction") != "data_to_noise":
            raise ValueError("This checkpoint does not record the current Flow Matching time direction")
        if args.train and config.get("split_seed", args.seed) != args.seed:
            raise ValueError("Resume requires the original validation split seed")
        load_model_weights(model, checkpoint["model"])
    if args.parallel and args.train:
        model = DDP(model, device_ids=[local_rank] if device.type == "cuda" else None)

    ema_model = EMA(model, args.ema_decay) if dist_util.is_main_process() and not args.no_ema else None
    if ema_model is not None and checkpoint is not None and checkpoint.get("ema") is not None:
        ema_model.load_state_dict(checkpoint["ema"])
    flow_matching = FlowMatching() if args.task == "generation" else None
    args.flow_time_direction = "data_to_noise" if flow_matching is not None else None
    criterion = Loss(args.loss, args.label_smoothing, task=args.task,
                     flow_matching=flow_matching, class_cond=args.class_cond)

    # Rank zero can spend longer than the default DDP timeout evaluating FID.
    fid_group = dist.new_group(timeout=timedelta(hours=2)) if args.parallel and fid_enabled else None
    fid_evaluator = None
    if dist_util.is_main_process() and fid_enabled:
        fid_evaluator = Evaluator("generation", device=device)
        reference = ReferenceImages(args.dataset, args.data_dir, "train", download=False)
        for images in DataLoader(reference, batch_size=args.batch_size, num_workers=args.num_workers):
            fid_evaluator.update_fid(images, real=True)
    if fid_group is not None:
        dist.barrier(group=fid_group)

    if args.resume:
        logdir = Path(args.logdir or Path(args.resume).parent).resolve()
        if dist_util.is_main_process():
            logdir.mkdir(parents=True, exist_ok=True)
    else:
        paths = [str(generate_logdir(args)) if dist_util.is_main_process() else None]
        if args.parallel:
            dist.broadcast_object_list(paths, src=0)
        logdir = Path(paths[0])
    args.logdir = str(logdir)
    config = vars(args).copy()
    args.precision = {"fp16": torch.float16, "bf16": torch.bfloat16}[args.precision]

    return SimpleNamespace(
        rank=rank, device=device, logdir=logdir, config=config, model=model, ema_model=ema_model,
        train_loader=train_loader, val_loader=val_loader, test_loader=test_loader, sampler=sampler,
        image_shape=image_shape, num_classes=num_classes, criterion=criterion, flow_matching=flow_matching,
        fid_evaluator=fid_evaluator, fid_group=fid_group,
    )


def main():
    args = parse_args()
    if not args.train and (not args.eval or not args.resume):
        raise ValueError("Evaluation-only mode requires --eval true and --checkpoint")
    if not args.train and int(os.environ.get("RANK", "0")) != 0:
        return
    checkpoint = load_checkpoint(args.resume) if args.resume else None
    try:
        run = init(args, checkpoint)
        if args.train:
            train(args, run, checkpoint)
        elif dist_util.is_main_process():
            metrics = eval(args, run, run.test_loader)
            if run.fid_evaluator is not None:
                metrics.update(eval(args, run, fid_evaluator=run.fid_evaluator))
            write_metrics(run.logdir / "eval_metrics.csv", [dict(split="test", **metrics)])
            print(metrics)
        dist_util.dist_barrier()
    finally:
        dist_util.cleanup_dist()


if __name__ == "__main__":
    main()
