import argparse, json, math, os
from pathlib import Path
import torch
import main as pipeline
from datasets.vision import image_transform, open_image_split, image_loader

def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--mqp_gap_output", required=True)
    extra, rest = parser.parse_known_args()
    args = pipeline.parse_args(rest)
    if args.train or not args.eval or not args.resume or args.parallel or args.task!="classification":
        raise ValueError("Expected evaluation-only classification checkpoint.")
    ckpt = Path(args.resume).resolve()
    output = Path(extra.mqp_gap_output)
    stat = ckpt.stat()
    try:
        ctx = pipeline.init(args)
        if ctx["checkpoint"]["epoch"] != args.total_epoch:
            raise ValueError("Expected final checkpoint.")
        clean = open_image_split(args, "train", image_transform(args, training=False))
        train_loader = image_loader(args, clean, ctx["device"], torch.Generator().manual_seed(args.seed))
        @torch.inference_mode()
        def losses(loader):
            values=[]
            for _,_,model in ctx["predictors"]:
                model.eval()
                total=count=0
                for inputs,targets in loader:
                    inputs=inputs.to(ctx["device"])
                    targets=targets.to(ctx["device"])
                    logits=model(inputs)
                    total+=torch.nn.functional.cross_entropy(logits.float(),targets,reduction="sum").item()
                    count+=targets.numel()
                if count!=len(loader.dataset): raise RuntimeError("Incomplete evaluation split.")
                values.append(total/count)
            return values
        train, test = losses(train_loader), losses(ctx["test_loader"])
        if not all(math.isfinite(v) and v>=0 for v in train+test):
            raise ValueError("Invalid cross-entropy.")
        if (ckpt.stat().st_size, ckpt.stat().st_mtime_ns)!=(stat.st_size,stat.st_mtime_ns):
            raise RuntimeError("Checkpoint changed during evaluation.")
        result = dict(protocol="clean_full_split_ce_v1", seed=args.seed, epoch=args.total_epoch,
                      model=args.model, dataset=args.dataset, betas=list(args.ema_decay),
                      checkpoint=ckpt.name, checkpoint_size=stat.st_size,
                      checkpoint_mtime_ns=stat.st_mtime_ns, train_count=len(clean),
                      test_count=len(ctx["test_loader"].dataset), train_loss=train, test_loss=test)
        tmp = output.with_suffix(".tmp")
        tmp.write_text(json.dumps(result,indent=2),encoding="utf-8")
        os.replace(tmp,output)
    finally:
        pipeline.dist_util.cleanup_dist()

if __name__=="__main__":
    main()
