"""Evaluation helpers called by main.py; no separate entry point."""
from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
from tools import dist_util
from tools.utils import load_checkpoint, unwrap_model
import math
import torch
from torch.nn import functional as F
from .evaluator import Evaluator


@contextmanager
def evaluation_model(model, clean_loader=None, device=None):
    """Recalibrate BN temporarily and restore all training states and buffers."""
    flags = [(m, m.training) for m in model.modules()]
    norms = [m for m in model.modules() if isinstance(m, torch.nn.modules.batchnorm._BatchNorm) and m.track_running_stats]
    saved = [(m, m.running_mean.clone(), m.running_var.clone(), m.num_batches_tracked.clone(), m.momentum) for m in norms]
    model.eval()
    try:
        if clean_loader is not None and norms:
            with torch.no_grad():
                for m in norms:
                    m.reset_running_stats(); m.momentum=None; m.train()
                for x, _ in clean_loader:
                    if len(x)>1:
                        model(x.to(device))
                        dist_util.mark_step(device)
                model.eval()
        yield model
    finally:
        with torch.no_grad():
            for m, mean, var, count, momentum in saved:
                m.running_mean.copy_(mean); m.running_var.copy_(var); m.num_batches_tracked.copy_(count); m.momentum=momentum
        for m, flag in flags:
            m.training=flag


@torch.no_grad()
def evaluate(args, model, loader, device, *, logit_norm=False):
    evaluator = Evaluator(args.task)
    hidden = None
    norm_sum = max_abs = max_centered = 0.
    count = 0
    for x, y in loader:
        x, y = x.to(device), y.to(device)
        if args.task == "language":
            logits, hidden = model(x, hidden)
            logits, y = logits.reshape(-1, logits.shape[-1]), y.reshape(-1)
            evaluator.update_language(F.cross_entropy(logits.float(), y), num_tokens=y.numel())
        else:
            logits = model(x)
            evaluator.update_classification(logits, y)
        if logit_norm:
            z = logits.float()
            norm_sum += z.double().norm(dim=-1).sum().item()
            max_abs = max(max_abs, z.abs().max().item())
            max_centered = max(max_centered, (z-z.mean(-1,keepdim=True)).abs().max().item())
            count += z.shape[0]
        dist_util.mark_step(device)
    metrics = evaluator.compute()
    if args.task == "classification":
        metrics["top1"] *= 100
    if logit_norm:
        metrics.update(logit_norm=norm_sum/count, logit_max_abs=max_abs,
                       centered_logit_max_abs=max_centered)
    return metrics


@torch.no_grad()
def evaluate_fid(args, model, flow, evaluator, device, *, scale=1., seed=None):
    evaluator.reset()
    gen_device = torch.device("cpu")
    generator = torch.Generator(device=gen_device).manual_seed(args.sampling_seed if seed is None else seed)
    for start in range(0,args.num_samples,args.sample_size):
        size=min(args.sample_size,args.num_samples-start)
        noise=torch.randn((size,args.in_chans,args.image_size,args.image_size),device=gen_device,generator=generator).to(device)
        kwargs={"y":torch.randint(args.num_classes,(size,),device=gen_device,generator=generator).to(device)} if args.class_cond else {}
        images=flow.sample(model,noise,device,num_steps=args.sample_steps,solver=args.solver,
                           guidance_scale=scale,cfg_interval=args.cfg_interval,**kwargs)
        expected_size=(args.pixel_image_size or args.image_size*8) if args.dataset=="imagenet_latent" else args.image_size
        if images.shape[-2:]!=(expected_size,expected_size):
            raise ValueError("Decoded image resolution does not match the FID reference")
        dist_util.mark_step(device)
        if device.type == "xla":
            images = images.cpu()
        evaluator.update_fid((images.clamp(-1,1)+1)/2,real=False)
    return evaluator.compute()


@torch.no_grad()
def paired_sensitivity(left, right, loader, device):
    from hooks.base import parameters, squared_distance
    distance = squared_distance(parameters(left), parameters(right), dtype=torch.float64, block_size=1_048_576)
    absolute = 0.; count=0
    with evaluation_model(left), evaluation_model(right):
        for x,y in loader:
            x,y=x.to(device),y.to(device)
            a=F.cross_entropy(left(x).float(),y,reduction="none")
            b=F.cross_entropy(right(x).float(),y,reduction="none")
            dist_util.mark_step(device)
            absolute+=(a-b).abs().double().sum().item();count+=len(y)
    return dict(parameter_l2=math.sqrt(distance),mean_absolute_loss_difference=absolute/count,n_eval=count)


@torch.no_grad()
def evaluate_run(args,ctx,epoch,step,*,cfg_scales=None,is_final=True):
    if not dist_util.is_main_process(): return []
    log=ctx["log"]; best=[]; device=ctx["device"]
    if ctx["hooks"]: ctx["hooks"].on_eval(step)
    predictors = ctx["predictors"]
    for name,model in predictors:
        bn_when=args.protocol.get("bn_recalibrate_when","every_eval")
        should_recalibrate=(args.bn_policy=="recalibrate") and (bn_when=="every_eval" or is_final)
        bn=(ctx.get("bn_loader") or ctx["clean_loader"]) if should_recalibrate else None
        with evaluation_model(model,bn,device):
            if args.task=="generation":
                if ctx["fid"] is None: continue
                for scale in cfg_scales or [args.cfg_scale]:
                    metrics=evaluate_fid(args,model,ctx["flow"],ctx["fid"],device,scale=scale)
                    log.append("eval",step=step,epoch=epoch,method=name,split="fid",cfg_scale=scale,
                               solver=args.solver,sample_steps=args.sample_steps,
                               sample_size=args.sample_size,num_samples=args.num_samples,
                               sampling_seed=args.sampling_seed,**metrics)
                    print(f"step={step} {name} CFG={scale:g}: {metrics}")
                continue
            splits={"val":ctx["val_loader"],"test":ctx["test_loader"]}
            if args.clean_eval: splits["train_clean"]=ctx["clean_loader"]
            results={}
            for split,loader in splits.items():
                if loader is None: continue
                metrics=evaluate(args,model,loader,device,logit_norm="logit_norm" in args.hooks)
                results[split]=metrics
                log.append("eval",step=step,epoch=epoch,method=name,split=split,
                           bn_recalibrated=bool(bn is not None),**metrics)
            if "train_clean" in results and "test" in results:
                log.append("gap",step=step,epoch=epoch,method=name,train_loss=results["train_clean"]["loss"],
                           test_loss=results["test"]["loss"],gap=results["test"]["loss"]-results["train_clean"]["loss"])
            key="top1" if args.task=="classification" else "perplexity"
            chosen=results.get("val",results.get("test",{})).get(key)
            if args.save_best and chosen is not None:
                old=ctx["best_metrics"].get(name,-math.inf if key=="top1" else math.inf)
                if (chosen>old if key=="top1" else chosen<old):
                    ctx["best_metrics"][name]=chosen; best.append(f"best_{name}")
            print(f"step={step} {name}: {results.get('val',results.get('test',{}))}")
    # Paired replace-one compares with the base checkpoint at exactly this epoch.
    if getattr(args,"pair_base",None):
        base=load_checkpoint(Path(args.pair_base)/"checkpoints.pth", f"epoch_{epoch:04d}")
        reference=deepcopy(unwrap_model(ctx["model"]))
        loader=ctx["val_loader"] or ctx["test_loader"]
        for name,model in predictors:
            reference.load_state_dict(base["model"] if name=="online" else base["ema"][name]["model"])
            metrics=paired_sensitivity(reference,model,loader,device)
            log.append("replace_one",step=step,epoch=epoch,method=name,fork_epoch=args.fork_epoch,
                       base_seed=args.seed,replacement_id=args.replacement_id,**metrics)
    log.flush()
    return best


@torch.no_grad()
def preview(args,ctx,step):
    if not dist_util.is_main_process(): return
    from torchvision.utils import save_image
    device=ctx["device"]
    gen_device = torch.device("cpu")
    g=torch.Generator(device=gen_device).manual_seed(args.sampling_seed)
    noise=torch.randn((args.sample_size,args.in_chans,args.image_size,args.image_size),generator=g,device=gen_device).to(device)
    kw={"y":torch.randint(args.num_classes,(args.sample_size,),device=gen_device,generator=g).to(device)} if args.class_cond else {}
    folder = Path(args.logdir) / "samples"
    folder.mkdir(parents=True, exist_ok=True)
    for name,model in ctx["predictors"]:
        samples=ctx["flow"].sample(model,noise,device,num_steps=args.sample_steps,solver=args.solver,guidance_scale=args.cfg_scale,cfg_interval=args.cfg_interval,**kw)
        dist_util.mark_step(device)
        save_image((samples.clamp(-1,1)+1).cpu()/2,folder/f"step_{step:08d}_{name}.png")
