#!/usr/bin/env python3
"""Build the exact FID reference caches used by EMA-MQP, without training.

Run from the project root: python -m evaluations.build_fid_reference --datasets cifar10 mnist
"""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NATIVE_SIZE = {"cifar10": 32, "mnist": 28, "cifar100": 32, "imagenet": 256}
EXPECTED_COUNT = {"cifar10": 50_000, "mnist": 60_000, "cifar100": 50_000, "imagenet": 1_281_167}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--datasets", nargs="+", choices=list(NATIVE_SIZE),
                        default=["cifar10", "mnist"])
    parser.add_argument("--data-dir", type=Path, default=ROOT / "data")
    parser.add_argument("--batch-size", type=int, default=16)
    parser.add_argument("--num-workers", type=int, default=2)
    parser.add_argument("--device", default="auto",
                        help="auto, cpu, cuda, or cuda:0")
    parser.add_argument("--image-size", type=int, default=None,
                        help="Optional resolution override for a single dataset.")
    args = parser.parse_args()
    if args.batch_size < 1 or args.num_workers < 0:
        parser.error("batch-size must be positive and num-workers nonnegative")
    if args.image_size is not None and (
            args.image_size < 1 or len(args.datasets) != 1):
        parser.error("image-size must be positive and used with one dataset")

    if not (ROOT / "evaluations" / "fid_cache.py").is_file():
        parser.error("Place this script in the EMA-MQP project root.")
    import torch
    from torch.utils.data import DataLoader
    from datasets.vision import ReferenceImages
    from evaluations.evaluator import Evaluator
    from evaluations.fid_cache import (
        default_ref_batch, reference_protocol, load_reference,
    )

    device = torch.device(
        ("cuda" if torch.cuda.is_available() else "cpu")
        if args.device == "auto" else args.device
    )
    if device.type not in ("cpu", "cuda"):
        parser.error("FID supports CPU or CUDA only")
    if device.type == "cuda" and not torch.cuda.is_available():
        parser.error("CUDA is not available in this environment")
    print(f"FID device: {device}", flush=True)

    for dataset in dict.fromkeys(args.datasets):
        size = args.image_size or NATIVE_SIZE[dataset]
        path = ROOT / default_ref_batch(dataset, size)
        # Exactly the same unaugmented train-split loader as main.py.
        reference = ReferenceImages(
            dataset, str(args.data_dir), "train", image_size=size
        )
        if len(reference) != EXPECTED_COUNT[dataset]:
            raise RuntimeError(f"Unexpected {dataset} train split size: {len(reference)}")
        loader = DataLoader(
            reference, batch_size=args.batch_size, shuffle=False,
            num_workers=args.num_workers, pin_memory=device.type == "cuda",
            generator=torch.Generator().manual_seed(0),
        )
        protocol = reference_protocol(dataset, size, len(reference))
        print(f"Preparing {dataset}: {len(reference):,} images, {size}x{size}",
              flush=True)
        evaluator = Evaluator("generation", device=device)
        # Existing valid cache is reused; incompatible caches are rejected.
        # No fake samples, no subset, no model training.
        evaluator.prepare_fid_reference(
            loader, path, dataset=dataset, image_size=size
        )
        if not load_reference(evaluator._fid, path, protocol):
            raise RuntimeError(f"Cache was not written: {path}")
        print(f"Verified: {path} ({path.stat().st_size / 2**20:.2f} MiB)",
              flush=True)
        del evaluator, loader, reference

    print("All requested FID reference caches verified.", flush=True)


if __name__ == "__main__":
    main()
