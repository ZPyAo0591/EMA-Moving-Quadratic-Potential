"""Evaluate final conditional checkpoint with CFG, without training or changing metrics.csv."""
import argparse, json, math
from pathlib import Path
import torch
import main as pipeline

def guided_fid(args, predictor, ctx, scale):
    device=ctx["device"]
    evaluator=ctx["fid_evaluator"]
    flow=ctx["flow_matching"]
    predictor.eval()
    evaluator.reset()
    # Same noise/label RNG protocol and sampling batch size as main.evaluate.
    rng=torch.Generator(device=device).manual_seed(args.seed+3)
    for start in range(0,args.num_samples,args.sample_size):
        n=min(args.sample_size,args.num_samples-start)
        noise=torch.randn((n,args.in_chans,args.image_size,args.image_size),device=device,generator=rng)
        labels=torch.randint(args.num_classes,(n,),device=device,generator=rng)
        # Both model families reserve num_classes as the null label when
        # trained with positive label dropout. The solver expects paired halves.
        paired_noise=torch.cat([noise,noise],dim=0)
        paired_labels=torch.cat([labels,torch.full_like(labels,args.num_classes)])
        images=flow.sample(predictor,paired_noise,device,num_steps=args.sample_steps,
                           solver=args.solver,guidance_scale=scale,y=paired_labels)[:n]
        evaluator.update_fid((images.clamp(-1,1)+1)/2,real=False)
    return float(evaluator.compute()["fid"])

def main():
    parser=argparse.ArgumentParser(add_help=False)
    parser.add_argument("--mqp_cfg_scale",type=float,required=True)
    parser.add_argument("--mqp_cfg_output",required=True)
    extra,remaining=parser.parse_known_args()
    args=pipeline.parse_args(remaining)
    if args.train or not args.eval or not args.resume or args.parallel:
        raise ValueError("CFG adapter is evaluation-only, single process, from checkpoint.")
    if args.task!="generation" or not args.class_cond or args.drop_label_prob<=0 or extra.mqp_cfg_scale<=1:
        raise ValueError("CFG requires a conditional model trained with positive label dropout and scale > 1.")
    output=Path(extra.mqp_cfg_output)
    if output.exists(): raise FileExistsError(output)
    ckpt=Path(args.resume).resolve()
    stat=ckpt.stat()
    try:
        ctx=pipeline.init(args)
        if int(ctx["checkpoint"]["epoch"])!=args.total_epoch:
            raise ValueError("Expected final checkpoint.")
        with torch.no_grad():
            values=[guided_fid(args,predictor,ctx,extra.mqp_cfg_scale)
                    for _,_,predictor in ctx["predictors"]]
        if not all(math.isfinite(v) and v>=0 for v in values):
            raise ValueError("Nonfinite or negative FID.")
        result=dict(seed=args.seed,epoch=args.total_epoch,model=args.model,dataset=args.dataset,
                    betas=list(args.ema_decay),scale=extra.mqp_cfg_scale,num_samples=args.num_samples,
                    sample_steps=args.sample_steps,solver=args.solver,sample_size=args.sample_size,
                    ref_batch=args.ref_batch,
                    checkpoint=ckpt.name,checkpoint_size=stat.st_size,
                    checkpoint_mtime_ns=stat.st_mtime_ns,values=values)
        with output.open("x",encoding="utf-8") as f: json.dump(result,f,indent=2)
        print("CFG evaluation saved:",output)
    finally:
        pipeline.dist_util.cleanup_dist()

if __name__=="__main__":
    main()
