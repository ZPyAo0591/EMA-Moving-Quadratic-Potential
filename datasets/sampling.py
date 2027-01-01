"""Deterministic image splits and draws shared by training and replace-one."""
import random
import numpy as np
import torch
import torch.distributed as dist
from tools import dist_util
from .data_loader import load_dataset
from torch.utils.data import Dataset, Sampler, Subset, DataLoader
from .vision import VisionData


def stratified_indices(targets, train_size, val_size, seed):
    labels = np.asarray(targets)
    rng = np.random.default_rng(seed)
    groups, priorities = [], []
    for label in np.unique(labels):
        ids = rng.permutation(np.flatnonzero(labels == label))
        groups.append(ids)
        priorities.append((np.arange(len(ids)) + .5) / len(ids))
    ids = np.concatenate(groups)
    order = ids[np.argsort(np.concatenate(priorities), kind="stable")]
    val_size = val_size or 0
    train_size = len(order)-val_size if train_size is None else train_size
    if train_size < 1 or val_size < 0 or train_size + val_size > len(order):
        raise ValueError("Invalid train/validation split sizes")
    return order[val_size:val_size+train_size], order[:val_size], order[val_size+train_size:]


class SeededDataset(Dataset):
    """Seed each augmentation draw independently, including WR duplicates."""
    def __init__(self, dataset):
        self.dataset = dataset

    def __len__(self):
        return len(self.dataset)

    def __getitem__(self, item):
        index, seed = item
        py_state, np_state = random.getstate(), np.random.get_state()
        with torch.random.fork_rng(devices=[]):
            try:
                random.seed(seed)
                np.random.seed(seed % 2**32)
                torch.random.default_generator.manual_seed(seed)
                return self.dataset[index]
            finally:
                random.setstate(py_state)
                np.random.set_state(np_state)


class EpochSampler(Sampler):
    def __init__(self, size, batch_size, *, seed, sampling="rr", rank=0, world_size=1):
        if sampling not in ("rr", "wr") or not 1 <= batch_size <= size or batch_size % world_size:
            raise ValueError("Invalid sampling mode or global batch size")
        self.size, self.batch_size = size, batch_size
        self.seed, self.sampling, self.epoch = seed, sampling, 0
        self.rank, self.world_size = rank, world_size
        self.count = (size // batch_size) * batch_size

    def set_epoch(self, epoch):
        self.epoch = epoch

    def __len__(self):
        return self.count // self.world_size

    def __iter__(self):
        g = torch.Generator().manual_seed(self.seed + 1000003*self.epoch)
        if self.sampling == "rr":
            indices = torch.randperm(self.size, generator=g)[:self.count]
        else:
            indices = torch.randint(self.size, (self.count,), generator=g)
        seeds = torch.randint(0, 2**31, (self.count,), generator=g)
        return iter(zip(indices[self.rank::self.world_size].tolist(), seeds[self.rank::self.world_size].tolist()))


def build_image_training(args, device, *, rank=0, world_size=1):
    data = VisionData(args)
    original = data.dataset("train", training=True)
    clean = data.dataset("train") if not data.is_latent and args.task == "classification" else None
    test = data.dataset("test") if "test" in data.splits else None
    val = data.dataset("val") if "val" in data.splits else None
    train_ids = np.arange(len(original)); val_ids = unused = np.empty(0, dtype=int)
    if args.train_size is not None or args.val_size:
        if not hasattr(original, "targets") or clean is None:
            raise ValueError("Explicit stratified splits require an image classification dataset with targets")
        train_ids, val_ids, unused = stratified_indices(original.targets, args.train_size, args.val_size, args.split_seed)
    if getattr(args, "replace_slot", None) is not None:
        replacement = args.replacement_index
        if not 0 <= args.replace_slot < len(train_ids) or replacement not in unused:
            raise ValueError("Replacement must come from the unused training pool")
        train_ids = train_ids.copy()
        train_ids[args.replace_slot] = replacement
    if len(val_ids):
        val = Subset(clean, val_ids.tolist())
    train = Subset(original, train_ids.tolist()) if len(train_ids) != len(original) or getattr(args, "replace_slot", None) is not None else original
    clean_train = Subset(clean, train_ids.tolist()) if clean is not None else None
    sampler = EpochSampler(len(train), args.global_batch_size, seed=args.seed, sampling=args.sampling, rank=rank, world_size=world_size)
    generator = torch.Generator().manual_seed(args.seed + rank)
    loader = DataLoader(SeededDataset(train), batch_size=args.batch_size, sampler=sampler,
                        num_workers=args.num_workers, pin_memory=device.type=="cuda", generator=generator, drop_last=True)
    def eval_loader(dataset):
        return None if dataset is None else data.loader(dataset, device)
    bn_loader = None
    if clean_train is not None:
        perm = np.random.default_rng(0).permutation(len(clean_train)).tolist()
        bn_dataset = Subset(clean_train, perm)
        bn_loader = DataLoader(bn_dataset, batch_size=128, shuffle=False, drop_last=False,
                               num_workers=args.num_workers, pin_memory=device.type == "cuda")
    return dict(train_loader=loader, val_loader=eval_loader(val), test_loader=eval_loader(test),
                clean_loader=eval_loader(clean_train), bn_loader=bn_loader, sampler=sampler, N=len(train),
                info=data.info, train_ids=train_ids, val_ids=val_ids, unused=unused)


class FixedTokenBatches:
    """Drop the short final token window and incomplete accumulation group."""
    def __init__(self, loader, args):
        self.loader, self.args = loader, args
        length = loader.stream_length if hasattr(loader,"stream_length") else len(loader.tokens)
        self.length = ((length-1)//args.bptt)//args.grad_accumulation*args.grad_accumulation
        if self.length < 1:
            raise ValueError("Too few full token windows for the requested batch")
    def __len__(self):
        return self.length
    def __iter__(self):
        from itertools import islice
        return islice(iter(self.loader),self.length)


def build_training_dataset(args, device):
    rank = dist.get_rank() if args.parallel else 0
    if args.task == "language":
        if rank:
            dist_util.dist_barrier()
        train,val,test,_,_,_,ntoken=load_dataset(args,device)
        if args.parallel and rank == 0:
            dist_util.dist_barrier()
        if getattr(train,"batch_size",args.batch_size)!=args.batch_size:
            raise ValueError("Training token corpus is smaller than the requested batch")
        args.ntoken=ntoken
        train=FixedTokenBatches(train,args)
        # Operational sequence count for the chosen fixed-window data format.
        N=len(train)*args.batch_size*args.world_size
        return dict(train_loader=train,val_loader=val,test_loader=test,clean_loader=None,bn_loader=None,sampler=None,N=N)
    if rank:
        dist_util.dist_barrier()
    bundle = build_image_training(args,device,rank=rank,world_size=args.world_size)
    if args.parallel and rank == 0:
        dist_util.dist_barrier()
    channels,size,classes=bundle["info"]
    for key,value in (("in_chans",channels),("image_size",size),("num_classes",classes)):
        current=getattr(args,key)
        if current is not None and current != value:
            raise ValueError(f"{key}={current} does not match dataset metadata {value}")
        setattr(args,key,value)
    return bundle
