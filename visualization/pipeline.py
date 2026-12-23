"""Pipeline utilities."""
from .common import (
    MAIN_SOURCE_FIGURES,
    Path,
    np,
)
from .plot_io import (
    METRIC_SPEC,
    _num,
    csv,
    defaultdict,
    yaml,
)
from .plan import (
    ANCHOR,
    BASE_CASES,
    Counter,
    DATA_ROOT,
    DESIGNS,
    EXISTING_LOG_ROOTS,
    HEAVY_MODELS,
    IMAGE_INFO,
    PAPER_SEEDS,
    PILOT_SEEDS,
    PLAN,
    REPO_ROOT,
    RUN_LOG_ROOT,
    STAGE_ORDER,
    case_seeds,
    json,
    shlex,
    subprocess,
    sys,
    workload_label,
)

# Safe defaults: dry-run only. Change these deliberately to start training.
LAUNCH_STAGE="baseline"  # baseline | sweeps | generation | generation_mnist | minimax | pilot
LAUNCH_BLOCKS=[]  # e.g. ["optimizer_lenet"] with sweeps
LAUNCH_CASE_IDS=[]  # optional exact case IDs
LAUNCH_SEEDS=None  # None: all three research seeds, or one smoke-test seed
INCLUDE_GENERATION_PILOT=False
RUN_TRAINING=False
EXPORT_RUN_MANIFEST=False
ALLOW_HEAVY_MODELS=False
ENABLE_SCALAR_TRACE=True  # LeNet optimizer cases + ResNet/ViT/GPT2 baseline; beta=.99
ENABLE_REAL_SCHEDULE_COMPARISON=True  # two extra EMA copies on the existing LeNet/AdamW baseline only
MQP_SNAPSHOT_DEVICE="model"  # or "cpu"
MAX_LAUNCH_RUNS=30  # raise explicitly after inspecting selected workload
CONTINUE_ON_FAILURE=False

def cli_value(v):
    if isinstance(v,bool): return ["True" if v else "False"]
    if isinstance(v,(tuple,list)): return [str(x) for x in v]
    return [str(v)]

def launch_args(case,seed,trace_enabled=None):
    f=case["flags"]
    trace_enabled=ENABLE_SCALAR_TRACE if trace_enabled is None else trace_enabled
    trace=bool(case["trace"] and trace_enabled)
    schedule=bool(ENABLE_REAL_SCHEDULE_COMPARISON and case["id"]==BASE_CASES[ANCHOR])
    if case["subset"]: raise ValueError("The v5 plan uses full datasets only")
    if schedule and not trace: raise ValueError("Schedule comparison requires tracing; keep both flags on")
    argv=[sys.executable, "-m", "hooks.notebook", "--mqp_snapshot_device", MQP_SNAPSHOT_DEVICE] if trace else [sys.executable,"main.py"]
    if schedule: argv.append("--mqp_schedule_compare")
    for key,v in f.items(): argv+=["--"+key,*cli_value(v)]
    argv+=["--seed",str(seed),"--data_dir",str(DATA_ROOT.resolve()),
           "--logdir",str((RUN_LOG_ROOT/case["id"]).resolve())]
    return argv


def select_launch_cases():
    assert LAUNCH_STAGE in STAGE_ORDER
    seeds=PILOT_SEEDS if LAUNCH_STAGE=="pilot" else PAPER_SEEDS
    if LAUNCH_SEEDS is not None:
        assert set(LAUNCH_SEEDS)<=set(seeds) and len(set(LAUNCH_SEEDS))==len(LAUNCH_SEEDS)
    cases=[p for p in PLAN.values() if p["stage"]==LAUNCH_STAGE]
    # A named sweep block may include its shared baseline; the execution
    # gate skips completed seeds. The default sweeps stage adds only 9 cases.
    if LAUNCH_STAGE=="sweeps" and LAUNCH_BLOCKS:
        cases += [PLAN[BASE_CASES[ANCHOR]]]
    if LAUNCH_STAGE=="pilot" and not INCLUDE_GENERATION_PILOT:
        cases=[p for p in cases if p["flags"]["task"]!="generation"]
    if LAUNCH_BLOCKS:
        missing=set(LAUNCH_BLOCKS)-set(DESIGNS)
        if missing: raise ValueError(f"Unknown comparison blocks: {missing}")
        ids={cid for name in LAUNCH_BLOCKS for _,cid in DESIGNS[name]["items"]}
        if not ids<=set(p["id"] for p in cases):
            raise ValueError("Requested block is outside the selected stage.")
        cases=[p for p in cases if p["id"] in ids]
    if LAUNCH_CASE_IDS:
        if not set(LAUNCH_CASE_IDS)<=set(p["id"] for p in cases):
            raise ValueError("Requested case is outside the selected stage/block.")
        cases=[p for p in cases if p["id"] in LAUNCH_CASE_IDS]
    if not ALLOW_HEAVY_MODELS:
        cases=[p for p in cases if p["flags"]["model"] not in HEAVY_MODELS]
    return cases

RUN_MANIFEST=[]
SELECTED_RUNS=None
REAL_RECORDS=[]
CASE_DATA={}
CASE_STATUS={}
def configure(stage="baseline", *, blocks=(), case_ids=(), seeds=None, run_training=False, export=False, include_generation_pilot=False, allow_heavy_models=False, save_stats=True, schedule_compare=True, snapshot_device="model", max_runs=30, continue_on_failure=False):
    global LAUNCH_STAGE, LAUNCH_BLOCKS, LAUNCH_CASE_IDS, LAUNCH_SEEDS, INCLUDE_GENERATION_PILOT, RUN_TRAINING, EXPORT_RUN_MANIFEST, ALLOW_HEAVY_MODELS, ENABLE_SCALAR_TRACE, ENABLE_REAL_SCHEDULE_COMPARISON, MQP_SNAPSHOT_DEVICE, MAX_LAUNCH_RUNS, CONTINUE_ON_FAILURE, RUN_MANIFEST, SELECTED_CASES, ACTIVE_SEEDS, SELECTED_RUNS
    LAUNCH_STAGE = stage
    LAUNCH_BLOCKS = list(blocks)
    LAUNCH_CASE_IDS = list(case_ids)
    LAUNCH_SEEDS = seeds
    INCLUDE_GENERATION_PILOT = include_generation_pilot
    RUN_TRAINING = run_training
    EXPORT_RUN_MANIFEST = export
    ALLOW_HEAVY_MODELS = allow_heavy_models
    ENABLE_SCALAR_TRACE = save_stats
    ENABLE_REAL_SCHEDULE_COMPARISON = bool(save_stats and schedule_compare)
    MQP_SNAPSHOT_DEVICE = snapshot_device
    MAX_LAUNCH_RUNS = max_runs
    CONTINUE_ON_FAILURE = continue_on_failure
    # Full manifest is generated in memory even in dry-run mode.
    RUN_MANIFEST=[dict(case_id=p["id"],tier=p["tier"],stage=p["stage"],seed=seed,workload=workload_label(p["workload"]),
                       blocks=p["blocks"],argv=launch_args(p,seed),flags=p["flags"],subset=p["subset"],
                       subset_seed=p["subset_seed"],trace_eligible=p["trace"])
                  for stage in STAGE_ORDER for p in PLAN.values() if p["stage"]==stage for seed in case_seeds(p)]
    SELECTED_CASES=select_launch_cases()
    ACTIVE_SEEDS=(PILOT_SEEDS if LAUNCH_STAGE=="pilot" else PAPER_SEEDS) if LAUNCH_SEEDS is None else tuple(LAUNCH_SEEDS)
    SELECTED_RUNS=[(p,seed) for p in SELECTED_CASES for seed in ACTIVE_SEEDS]
    print("Selected stage:",LAUNCH_STAGE,"| cases:",len(SELECTED_CASES),"| runs:",len(SELECTED_RUNS))
    for p,seed in SELECTED_RUNS[:2]: print(shlex.join(launch_args(p,seed)))
    if EXPORT_RUN_MANIFEST:
        RUN_LOG_ROOT.mkdir(parents=True,exist_ok=True)
        (RUN_LOG_ROOT/"run_manifest.json").write_text(json.dumps(RUN_MANIFEST,indent=2),encoding="utf-8")
        (RUN_LOG_ROOT/"comparison_designs.json").write_text(json.dumps(DESIGNS,indent=2),encoding="utf-8")
    if RUN_TRAINING:
        import torch
        if not torch.cuda.is_available():
            raise RuntimeError("The final research plan requires a CUDA GPU.")
        if any(p["flags"]["amp"] and p["flags"]["precision"]=="bf16" for p,_ in SELECTED_RUNS):
            if not torch.cuda.is_bf16_supported():
                raise RuntimeError("Selected training protocol requires CUDA BF16 support.")
        if any(p["flags"]["optim"]=="muon" for p,_ in SELECTED_RUNS) and not hasattr(torch.optim,"Muon"):
            raise RuntimeError("Muon requires PyTorch >=2.9; install the project requirements.")
        print("CUDA device:",torch.cuda.get_device_name(0),"| PyTorch:",torch.__version__)
    if not RUN_TRAINING: print("DRY RUN: no training or downloads requested.")

def npz_path(record):
    return record['path'].parent / 'research' / 'scalar_trace.npz'

def npz_data(record):
    root = str(REPO_ROOT.resolve())
    if root not in sys.path: sys.path.insert(0, root)
    from hooks import load_notebook_data
    return load_notebook_data(npz_path(record), record['cfg'], config_path=record['path'].with_name('config.yaml'))

def check_observations(case, record):
    f = case["flags"]
    ckpt = record["path"].parent / "checkpoints" / f"{f['task']}_{f['model']}_{f['dataset']}_{f['total_epoch']}.pth"
    if not ckpt.is_file():
        raise FileNotFoundError(f"Final checkpoint required for deferred evaluation: {ckpt}")
    if ENABLE_SCALAR_TRACE and case['trace']:
        x, schedule, meta = npz_data(record)
        if case['id']==BASE_CASES[ANCHOR] and ENABLE_REAL_SCHEDULE_COMPARISON and not schedule:
            raise ValueError(f"Missing EMA schedule evaluations: {record['path']}")

def metric_key(task):
    return METRIC_SPEC[task][0]

def metric_values(path,cfg):
    """Return epoch -> [online, EMA...] with finite complete observations."""
    key=metric_key(cfg["task"]); bs=[float(b) for b in cfg["ema_decay"]]
    out={}; tests={}; seen_epochs=set()
    with Path(path).open(newline="",encoding="utf-8") as f:
        for row in csv.DictReader(f):
            t=_num(row.get("epoch"))
            if not np.isfinite(t) or t!=int(t): continue
            t=int(t)
            if t in seen_epochs: raise ValueError(f"Duplicate epoch {t}: {path}")
            seen_epochs.add(t)
            vals=np.array([_num(row.get(key))]+[_num(row.get(f"{key}_ema_{b}")) for b in bs])
            if np.isfinite(vals).all():
                if cfg["task"]=="classification" and not np.all((vals>=0)&(vals<=100)):
                    raise ValueError(f"Top-1 outside percent range: {path}")
                if cfg["task"]!="classification" and np.any(vals<0):
                    raise ValueError(f"Negative PPL/FID: {path}")
                out[t]=vals
            if cfg["task"]=="language":
                k="test_metric (perplexity)"
                tv=np.array([_num(row.get(k))]+[_num(row.get(f"{k}_ema_{b}")) for b in bs])
                if np.isfinite(tv).all() and np.all(tv>=0): tests[t]=tv
    return out,tests

def scan_run_logs(roots):
    found=[]; seen=set()
    for root in roots:
        for cfgpath in sorted(Path(root).rglob("config.yaml")):
            path=cfgpath.with_name("metrics.csv").resolve()
            if path in seen: continue
            seen.add(path)
            cfgpath=path.with_name("config.yaml")
            if not cfgpath.is_file(): continue
            try:
                cfg=yaml.safe_load(cfgpath.read_text(encoding="utf-8")) or {}
                if not isinstance(cfg,dict) or cfg.get("task") not in METRIC_SPEC or not cfg.get("ema_decay"): continue
                if cfg.get("seed") is None: continue
                vals,tests=metric_values(path,cfg) if path.is_file() else ({},{})
                found.append(dict(path=path,cfg=cfg,values=vals,tests=tests))
            except (ValueError,TypeError,KeyError,OSError,yaml.YAMLError) as exc:
                print("Skipping invalid log:",path,exc)
    return found

def case_matches(case,record):
    cfg=record["cfg"]; f=case["flags"]
    # Match explicit CLI settings; reject additional active training changes.
    if any(cfg.get(k)!=v for k,v in f.items()): return False
    if cfg.get("world_size",1)!=1 or cfg.get("resume"): return False
    if cfg.get("dropout") is not None or cfg.get("grad_clip") is not None: return False
    if int(cfg.get("mqp_train_subset",0))!=case["subset"]: return False
    if case["subset"] and int(cfg.get("mqp_subset_seed",-1))!=case["subset_seed"]: return False
    if cfg.get("seed") not in case_seeds(case): return False
    if f["task"]!="language" and "mqp_train_size" in cfg:
        if cfg["mqp_train_size"]!=(case["subset"] or IMAGE_INFO[f["dataset"]][3]): return False
    return True

def complete_record(case,r):
    f=case["flags"]; T=f["total_epoch"]; interval=f["eval_every"]
    required=set(range(interval,T+1,interval)) if interval>0 else set()
    if f["task"]!="generation": required.add(T)
    if T not in required: return False
    if not required<=set(r["values"]): return False
    if f["task"]=="language" and T not in r["tests"]: return False
    return True

def collect_case(case,records):
    matched=[r for r in records if case_matches(case,r) and complete_record(case,r)]
    by=defaultdict(list)
    for r in matched: by[r["cfg"]["seed"]].append(r)
    seeds=case_seeds(case)
    if any(len(by[s])>1 for s in seeds):
        return None,"ambiguous repeated seed"
    missing=[s for s in seeds if len(by[s])!=1]
    if missing: return None,"missing seeds "+str(missing)
    runs=[by[s][0] for s in seeds]
    epochs=sorted(set.intersection(*(set(r["values"]) for r in runs)))
    T=case["flags"]["total_epoch"]
    if T not in epochs or (case["tier"]!="pilot" and len(epochs)<2): return None,"insufficient common epochs"
    vals=np.array([[r["values"][t] for t in epochs] for r in runs])
    return dict(case=case,runs=runs,epochs=np.array(epochs),values=vals,
                betas=np.array(case["flags"]["ema_decay"]),seeds=tuple(seeds)), "complete"

def scan():
    global REAL_RECORDS, CASE_DATA, CASE_STATUS, ALL_LOG_ROOTS, MAIN_RENDERED
    if SELECTED_RUNS is None:
        configure()
    for name in list(MAIN_SOURCE_FIGURES):
        if name.startswith(('real_', '08_')): MAIN_SOURCE_FIGURES.pop(name)

    MAIN_RENDERED=set()

    ALL_LOG_ROOTS=[RUN_LOG_ROOT,*EXISTING_LOG_ROOTS]

    REAL_RECORDS=scan_run_logs(ALL_LOG_ROOTS)

    if RUN_TRAINING:
        if len(SELECTED_RUNS)>MAX_LAUNCH_RUNS:
            raise RuntimeError("Selected run count exceeds MAX_LAUNCH_RUNS; review and raise explicitly.")
        for case,seed in SELECTED_RUNS:
            matched=[r for r in REAL_RECORDS if case_matches(case,r) and r["cfg"]["seed"]==seed]
            done=[r for r in matched if complete_record(case,r)]
            if len(done)>1:
                raise RuntimeError(f"Ambiguous duplicate seed: {case['id']} / {seed}")
            if done:
                check_observations(case, done[0])
                print("Already complete:",case["id"],seed)
                continue
            if matched:
                raise RuntimeError(f"Incomplete run exists for {case['id']} seed {seed}; resolve or resume separately.")
            import time
            started=time.perf_counter()
            result=subprocess.run(launch_args(case,seed),cwd=REPO_ROOT.resolve(),check=False)
            elapsed_hours=(time.perf_counter()-started)/3600
            print(f"Run elapsed: {elapsed_hours:.3f} h | {case['id']} | seed={seed}")
            if result.returncode:
                print("Training failed:",case["id"],seed,"returncode",result.returncode)
                if not CONTINUE_ON_FAILURE: raise RuntimeError("Training failed; inspect the run before continuing.")
            REAL_RECORDS=scan_run_logs(ALL_LOG_ROOTS)
            if result.returncode==0:
                finished=[r for r in REAL_RECORDS if case_matches(case,r)
                          and r["cfg"]["seed"]==seed and complete_record(case,r)]
                if len(finished)!=1:
                    raise RuntimeError(f"Run exited without one complete matched log: {case['id']} / {seed}")
                check_observations(case, finished[0])
                timing=finished[0]["path"].with_name("run_walltime.json")
                timing.write_text(json.dumps(dict(case_id=case["id"],seed=seed,
                    elapsed_hours=elapsed_hours),indent=2),encoding="utf-8")

    CASE_DATA={}; CASE_STATUS={}

    for cid,case in PLAN.items():
        d,status=collect_case(case,REAL_RECORDS)
        CASE_STATUS[cid]=status
        if d is not None: CASE_DATA[cid]=d

    print("Usable log directories:",len(REAL_RECORDS),"| Complete planned cases:",len(CASE_DATA),"/",len(PLAN))

    print("Planned case status:",dict(Counter("complete" if s=="complete" else "ambiguous" if s.startswith("ambiguous") else "incomplete" for s in CASE_STATUS.values())))

    if not CASE_DATA: print("No complete planned training results yet. No real-data figure is fabricated.")

from .plan import describe_plan
