"""Plan utilities."""
from .common import (
    BETAS, BATCH_GRID,
)

import json, hashlib, math, sys, shlex, subprocess, zipfile
from collections import defaultdict, Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
DATA_ROOT = REPO_ROOT / "data"
RUN_LOG_ROOT = REPO_ROOT / "results"
EXISTING_LOG_ROOTS = []  # results only
PAPER_SEEDS = (0,1,2)  # real neural networks only; theory SEEDS unchanged
assert len(set(PAPER_SEEDS)) == 3
MIN_PAPER_SEEDS = 3

# Initial research budgets, not tuned hyperparameters or reported results.
# Increase these before final benchmark runs if convergence requires it.
EPOCHS = {"classification":200, "generation":200, "language":200}
MNIST_EPOCHS = 100
PTB_EPOCHS = 200
WIKITEXT2_EPOCHS = 100
DATASET_EPOCHS = {"mnist":MNIST_EPOCHS,"cifar10":200,"cifar100":200,
                  "ptb":PTB_EPOCHS,"wikitext2":WIKITEXT2_EPOCHS}
TASK_BATCH = {"classification":128, "generation":16, "language":32}
TASK_LR = {"classification":1e-3, "generation":1e-4, "language":3e-4}
DECAYS = tuple(float(b) for b in BETAS)
COVERAGE_DECAYS = (.9,.99,.999,.9999)
LIGHT_DECAYS = (.9,.99,.999)  # three EMA copies for generation and language
SELECTED_MODELS = {
    "classification": ("mlp","lenet","vgg11","resnet18","densenet121_k12","vit_tiny"),
    "generation": ("unet_28","unet_32","dit_s"),
    "language": ("lstm_200","gpt2_tiny"),
}
SELECTED_DATASETS = {"classification": ("mnist","cifar10","cifar100"),
                     "generation": ("cifar10","mnist"),
                     "language": ("ptb","wikitext2")}
PILOT_SEEDS = (PAPER_SEEDS[0],)  # smoke test only; never used for uncertainty bands
FID_SAMPLES = 50_000
FID_EVERY = 100
CFG_SCALE = 2.0
IMAGE_INFO = {"mnist":(1,28,10,60000),"cifar10":(3,32,10,50000),"cifar100":(3,32,100,50000)}
OPTIM_VARIANTS = {
    "SGD":("sgd",0.), "Momentum":("sgd",.9), "SignSGD":("signsgd",0.),
    "Adam":("adam",.9), "AdamW":("adamw",.9), "Muon":("muon",.9),
}
HEAVY_MODELS = {"resnet101","resnet152","densenet161","densenet201",
                "vit_base","vit_large","vit_huge","unet_64","unet_128","unet_256",
                "dit_b","dit_l","dit_xl","lstm_1500","gpt2_small","gpt2_medium","gpt2_large","gpt2_xl"}
TIER_RANK={"pilot":0,"core":1,"extended":2}
PLAN={}; DESIGNS={}

def workload(task,model,dataset,conditional=False):
    assert model in SELECTED_MODELS[task] and dataset in SELECTED_DATASETS[task]
    assert task=="generation" or not conditional
    return (task,model,dataset,bool(conditional))

def workload_label(w):
    task,model,data,cond=w
    return f"{model} / {data}" + ((" (cond.)" if cond else " (uncond.)") if task=="generation" else "")

def flags_for(w,**changes):
    task,model,data,cond=w
    f=dict(train=True,eval=True,task=task,model=model,dataset=data,
           augmentation="standard" if task=="classification" else "none",
           in_chans=3,image_size=32,num_classes=10,patch_size=4,
           class_cond=cond,drop_label_prob=.1,tie_weights=False,bptt=64,block_size=1024,
           loss="mse" if task=="generation" else "cross_entropy",label_smoothing=0.,
           optim="adamw",lr=TASK_LR[task],weight_decay=1e-4,momentum=.9,betas=[.9,.999],eps=1e-8,
           scheduler="cosine",warmup_steps=0,final_lr=0.,decay_epoch=max(1,EPOCHS[task]//3),lr_gamma=.1,
           total_epoch=EPOCHS[task],batch_size=TASK_BATCH[task],num_workers=2,
           parallel=False,amp=True,precision="bf16",grad_accumulation=1,
           ema_decay=list(DECAYS if model=="lenet" else COVERAGE_DECAYS if task=="classification" else LIGHT_DECAYS),
           solver="euler",sample_size=16,sample_steps=20,sample_freq=0,
           eval_every=FID_EVERY if task=="generation" else 5 if task=="classification" else 2,num_samples=FID_SAMPLES,
           save_every=0,save_best=False)
    if task!="generation":
        f["total_epoch"]=DATASET_EPOCHS[data]
        f["decay_epoch"]=max(1,f["total_epoch"]//3)
    if data in IMAGE_INFO:
        f["in_chans"],f["image_size"],f["num_classes"],_=IMAGE_INFO[data]
        if model.startswith("unet_"): f["image_size"]=int(model.split("_")[-1])
        # DiT uses the native dataset resolution and 2x2 patches.
        if model.startswith("dit_"): f["patch_size"]=2
    if model in HEAVY_MODELS:
        f["batch_size"]=min(f["batch_size"],8 if task=="generation" else 16 if task=="language" else 32)
        f["sample_size"]=min(f["sample_size"],f["batch_size"])
    f.update(changes)

    if f["optim"]=="signsgd": assert f["momentum"]==0
    assert len(f["ema_decay"])>=3 and len(set(f["ema_decay"]))==len(f["ema_decay"])
    assert all(0<b<1 for b in f["ema_decay"])
    assert f["batch_size"]>0 and f["total_epoch"]>0
    if task=="generation":
        assert f["eval_every"]>0 and f["total_epoch"]%f["eval_every"]==0
        if model.startswith("unet_"): assert f["image_size"]==int(model.split("_")[-1])
    if model.startswith(("vit_","dit_")): assert f["image_size"]%f["patch_size"]==0
    if model.startswith("gpt2_"): assert f["bptt"]<=f["block_size"]
    return f

def add_case(w,tier="core",*,subset=0,subset_seed=2026,trace=False,**changes):
    f=flags_for(w,**changes)
    if subset:
        assert w[0]=="classification" and 0<subset<=IMAGE_INFO[w[2]][3]
    # Trace is an observation option, not a second training configuration.
    key=json.dumps([f,int(subset),int(subset_seed) if subset else None],sort_keys=True,separators=(",",":"))
    cid=hashlib.sha256(key.encode()).hexdigest()[:14]
    if cid not in PLAN:
        PLAN[cid]=dict(id=cid,workload=w,tier=tier,flags=f,subset=int(subset),
                       subset_seed=int(subset_seed),trace=bool(trace),blocks=[])
    else:
        p=PLAN[cid]
        assert p["flags"]==f and p["subset"]==subset
        p["trace"] |= bool(trace)
        if TIER_RANK[tier]<TIER_RANK[p["tier"]]: p["tier"]=tier
    return cid

def add_design(name,kind,w,items,tier="core",**meta):
    # items are (comparison label, case ID); each case is trained only once.
    assert name not in DESIGNS and len({cid for _,cid in items})==len(items)
    DESIGNS[name]=dict(name=name,kind=kind,workload=w,items=list(items),tier=tier,**meta)
    for _,cid in items: PLAN[cid]["blocks"].append(name)



# Stage 1: ten small, full-data classification/language workloads.
# CIFAR-100 and WikiText-2 are required coverage; WikiText-103 is excluded.
BASELINE_WORKLOADS=[
    workload("classification","mlp","mnist"),
    workload("classification","lenet","mnist"),
    workload("classification","vgg11","cifar10"),
    workload("classification","resnet18","cifar10"),
    workload("classification","resnet18","cifar100"),
    workload("classification","densenet121_k12","cifar10"),
    workload("classification","vit_tiny","cifar10"),
    workload("language","lstm_200","ptb"),
    workload("language","gpt2_tiny","ptb"),
    workload("language","gpt2_tiny","wikitext2"),
]
# Stage 3: one unconditional and one label-dropout conditional model per family.
# CFG is inference only; no third training trajectory.
GENERATION_WORKLOADS=[
    workload("generation",model,"cifar10",cond)
    for model in ["unet_32","dit_s"] for cond in [False,True]
]
CORE_WORKLOADS=BASELINE_WORKLOADS+GENERATION_WORKLOADS
BASE_CASES={w:add_case(w) for w in CORE_WORKLOADS}
for w,cid in BASE_CASES.items():
    PLAN[cid]["stage"]="generation" if w[0]=="generation" else "baseline"

# Optional native-resolution MNIST generation, separate from the 69 core runs.
MNIST_GENERATION_WORKLOADS = [
    workload("generation", model, "mnist", cond)
    for model in ("unet_28", "dit_s") for cond in (False, True)
]
MNIST_GENERATION_CASES = {w: add_case(w, "extended") for w in MNIST_GENERATION_WORKLOADS}
for cid in MNIST_GENERATION_CASES.values():
    PLAN[cid]["stage"] = "generation_mnist"

# Stage 2: six optimizer variants and three batch/LR levels on LeNet/MNIST.
# The optimizer block holds LR and other shared settings fixed. It is a
# controlled EMA sensitivity study, NOT an optimizer-tuned performance ranking.
# The AdamW baseline is shared by all three blocks.
ANCHOR=BASELINE_WORKLOADS[1]
TRACE_ANCHORS={ANCHOR}
# Observation only: preserve all existing case IDs, training flags and seed counts.
CROSS_TRACE_WORKLOADS = [
    workload("classification","resnet18","cifar10"),
    workload("classification","vit_tiny","cifar10"),
    workload("language","gpt2_tiny","ptb"),
]
for w in CROSS_TRACE_WORKLOADS:
    PLAN[BASE_CASES[w]]["trace"] = True
items=[]
for label,(opt,mom) in OPTIM_VARIANTS.items():
    cid=add_case(ANCHOR,optim=opt,momentum=mom,trace=True)
    items.append((label,cid))
add_design("optimizer_lenet","optimizer",ANCHOR,items)
REAL_BATCH_GRID=[32,128,512]
REAL_LR_GRID=[3e-4,1e-3,3e-3]
add_design("batch_lenet","batch",ANCHOR,
           [(f"B={B}",add_case(ANCHOR,batch_size=B)) for B in REAL_BATCH_GRID])
add_design("lr_lenet","lr",ANCHOR,
           [(f"LR={lr:g}",add_case(ANCHOR,lr=lr)) for lr in REAL_LR_GRID])
for case in PLAN.values():
    case.setdefault("stage","sweeps")

# Cross-architecture comparison reuses existing CIFAR-10 baseline runs.
ws=[w for w in BASELINE_WORKLOADS if w[0]=="classification" and w[2]=="cifar10"]
add_design("architecture_cifar10","architecture",ws[0],[(w[1],BASE_CASES[w]) for w in ws])
# Dataset shifts with two datasets are visible in baseline panels and numerical
# reports; do not create extra low-information two-curve figures or rerun models.

# Optional one-seed smoke tests, separate from the research protocol.
# Generation smoke test is not selected by default.
PILOT_CASES=[]
for w in [ANCHOR,BASELINE_WORKLOADS[7],GENERATION_WORKLOADS[0]]:
    cid=add_case(w,"pilot",total_epoch=1,eval_every=1,
        ema_decay=[.9,.99,.999],num_samples=256 if w[0]=="generation" else FID_SAMPLES,
        sample_steps=2 if w[0]=="generation" else 20,trace=w[0]=="classification")
    PLAN[cid]["stage"]="pilot"
    PILOT_CASES.append(cid)

assert {p["flags"]["model"] for p in PLAN.values()}==set(sum((list(v) for v in SELECTED_MODELS.values()),[]))
assert {p["flags"]["dataset"] for p in PLAN.values()}==set(sum((list(v) for v in SELECTED_DATASETS.values()),[]))
assert {p["flags"]["optim"] for p in PLAN.values()}==set(v[0] for v in OPTIM_VARIANTS.values())
assert all(p["flags"]["dataset"]!="wikitext103" and p["subset"]==0 for p in PLAN.values())
# Optional empirical optimal-memory study. All seven decays share each
# online trajectory. Epoch budgets are independent cosine-schedule runs.
# T is reported as a nominal optimizer-step budget, not an observed counter.
MINIMAX_WORKLOAD = workload("classification", "resnet18", "cifar10")
MINIMAX_LR_RATIOS = (.1, .3, 1., 3., 10.)
MINIMAX_HORIZONS = (.25, .5, 1., 2., 4.)
MINIMAX_BASE_BATCH = 64
MINIMAX_BASE_EPOCHS = 100
MINIMAX_BASE_LR = TASK_LR["classification"]
MINIMAX_CASES = {}
for B in BATCH_GRID:
    for lr_ratio in MINIMAX_LR_RATIOS:
        for horizon in MINIMAX_HORIZONS:
            cid = add_case(MINIMAX_WORKLOAD, "extended", batch_size=B,
                           lr=round(MINIMAX_BASE_LR * lr_ratio, 10),
                           total_epoch=int(MINIMAX_BASE_EPOCHS * horizon),
                           decay_epoch=max(1, int(MINIMAX_BASE_EPOCHS * horizon)//3),
                           ema_decay=list(DECAYS))
            PLAN[cid]["stage"] = "minimax"
            MINIMAX_CASES[B, lr_ratio, horizon] = cid

for name, items in (
    ("minimax_batch", [(f"B={B}", MINIMAX_CASES[B, 1., 1.]) for B in BATCH_GRID]),
    ("minimax_lr", [(f"LR×{r:g}", MINIMAX_CASES[MINIMAX_BASE_BATCH, r, 1.]) for r in MINIMAX_LR_RATIOS]),
    ("minimax_horizon", [(f"T×{h:g}", MINIMAX_CASES[MINIMAX_BASE_BATCH, 1., h]) for h in MINIMAX_HORIZONS]),
):
    add_design(name, "minimax", MINIMAX_WORKLOAD, items, tier="extended", terminal="own")

def case_seeds(p):
    return PILOT_SEEDS if p["tier"]=="pilot" else PAPER_SEEDS
STAGE_ORDER=("baseline","sweeps","generation","generation_mnist","minimax","pilot")
for case in PLAN.values():
    if case["flags"]["task"] == "generation":
        f = case["flags"]
        data, size = f["dataset"], f["image_size"]
        f["ref_batch"] = ("./reference_batches/fid_stats_cifar_train.npz"
                          if (data, size) == ("cifar10", 32)
                          else f"./reference_batches/fid_stats_{data}_{size}_train.npz")

def describe_plan():
    print("Selected model families:",sum(map(len,SELECTED_MODELS.values())))
    for stage in STAGE_ORDER:
        ps=[p for p in PLAN.values() if p["stage"]==stage]
        print(f"{stage:12s}: {len(ps):2d} configurations, {sum(len(case_seeds(p)) for p in ps):2d} runs")
    print("Research runs:",sum(len(case_seeds(p)) for p in PLAN.values() if p["stage"] in ("baseline","sweeps","generation")))
    print("Optional minimax runs:", 3*len(MINIMAX_CASES), "(one-factor blocks: 42 runs)")
    print("Optional MNIST generation runs:", 3*len(MNIST_GENERATION_CASES))
    print("No training launched. MNIST generation and minimax are opt-in.")
