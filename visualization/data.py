"""Pipeline utilities."""

from pathlib import Path
from .plot_io import METRIC_SPEC, _num
import csv
import yaml
import sys
import json
import numpy as np
from collections import defaultdict
from experiments import config

def npz_path(record):
    return record['path'].parent / 'research' / 'scalar_trace.npz'

def npz_data(record):
    root = str(config.REPO_ROOT.resolve())
    if root not in sys.path:
        sys.path.insert(0, root)
    from hooks import load_notebook_data
    return load_notebook_data(npz_path(record), record['cfg'], config_path=record['path'].with_name('config.yaml'))

def metric_key(task):
    return METRIC_SPEC[task][0]

def metric_values(path,cfg):
    """Return epoch -> [online, EMA...] with finite complete observations."""
    key=metric_key(cfg["task"])
    bs=[float(b) for b in cfg["ema_decay"]]
    out={}
    tests={}
    seen_epochs=set()
    with Path(path).open(newline="",encoding="utf-8") as f:
        for row in csv.DictReader(f):
            t=_num(row.get("epoch"))
            if not np.isfinite(t) or t!=int(t):
                continue
            t=int(t)
            if t in seen_epochs:
                raise ValueError(f"Duplicate epoch {t}: {path}")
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
                if np.isfinite(tv).all() and np.all(tv>=0):
                    tests[t]=tv
    return out,tests

def scan_run_logs(roots):
    found=[]
    seen=set()
    for root in roots:
        for cfgpath in sorted(Path(root).rglob("config.yaml")):
            path=cfgpath.with_name("metrics.csv").resolve()
            if path in seen:
                continue
            seen.add(path)
            cfgpath=path.with_name("config.yaml")
            if not cfgpath.is_file():
                continue
            try:
                cfg=yaml.safe_load(cfgpath.read_text(encoding="utf-8")) or {}
                if not isinstance(cfg,dict) or cfg.get("task") not in METRIC_SPEC or not cfg.get("ema_decay"):
                    continue
                if cfg.get("seed") is None:
                    continue
                vals,tests=metric_values(path,cfg) if path.is_file() else ({},{})
                found.append(dict(path=path,cfg=cfg,values=vals,tests=tests))
            except (ValueError,TypeError,KeyError,OSError,yaml.YAMLError) as exc:
                print("Skipping invalid log:",path,exc)
    return found

def case_matches(case,record):
    cfg=record["cfg"]
    f=case["flags"]
    # Match explicit CLI settings; reject additional active training changes.
    if any(cfg.get(k)!=v for k,v in f.items()):
        return False
    if cfg.get("world_size",1)!=1 or cfg.get("resume"):
        return False
    if cfg.get("dropout") is not None or cfg.get("grad_clip") is not None:
        return False
    if int(cfg.get("mqp_train_subset",0))!=case["subset"]:
        return False
    if case["subset"] and int(cfg.get("mqp_subset_seed",-1))!=case["subset_seed"]:
        return False
    if cfg.get("seed") not in config.case_seeds(case):
        return False
    if f["task"]!="language" and "mqp_train_size" in cfg:
        if cfg["mqp_train_size"]!=(case["subset"] or config.IMAGE_INFO[f["dataset"]][3]):
            return False
    return True

def complete_record(case,r):
    f=case["flags"]
    T=f["total_epoch"]
    interval=f["eval_every"]
    required=set(range(interval,T+1,interval)) if interval>0 else set()
    if f["task"]!="generation":
        required.add(T)
    if T not in required:
        return False
    if not required<=set(r["values"]):
        return False
    if f["task"]=="language" and T not in r["tests"]:
        return False
    return True

def collect_case(case,records):
    matched=[r for r in records if case_matches(case,r) and complete_record(case,r)]
    by=defaultdict(list)
    for r in matched:
        by[r["cfg"]["seed"]].append(r)
    seeds=config.case_seeds(case)
    if any(len(by[s])>1 for s in seeds):
        return None,"ambiguous repeated seed"
    missing=[s for s in seeds if len(by[s])!=1]
    if missing:
        return None,"missing seeds "+str(missing)
    runs=[by[s][0] for s in seeds]
    epochs=sorted(set.intersection(*(set(r["values"]) for r in runs)))
    T=case["flags"]["total_epoch"]
    if T not in epochs or (case["tier"]!="pilot" and len(epochs)<2):
        return None,"insufficient common epochs"
    vals=np.array([[r["values"][t] for t in epochs] for r in runs])
    return dict(case=case,runs=runs,epochs=np.array(epochs),values=vals,
                betas=np.array(case["flags"]["ema_decay"]),seeds=tuple(seeds)), "complete"


def load(root=config.RUN_LOG_ROOT, *, roots=None):
    """Read existing experiment logs; never launch training or evaluation."""
    records = scan_run_logs([Path(root)] if roots is None else roots)
    cases, status = {}, {}
    for cid, case in config.PLAN.items():
        d, status[cid] = collect_case(case, records)
        if d is not None:
            cases[cid] = d
    print(f"Complete planned cases: {len(cases)}/{len(config.PLAN)}; logs: {len(records)}")
    return dict(CASE_DATA=cases, CASE_STATUS=status, REAL_RECORDS=records)


def final_checkpoint(record):
    f = record['cfg']
    return record['path'].parent / 'checkpoints' / f"{f['task']}_{f['model']}_{f['dataset']}_{f['total_epoch']}.pth"


def cfg_result_path(record):
    return record['path'].with_name(f'cfg_fid_scale{config.CFG_SCALE:g}.json')


def read_cfg_result(record):
    path = cfg_result_path(record)
    ckpt = final_checkpoint(record)
    if not path.is_file() or not ckpt.is_file():
        return None
    f = record['cfg']
    st = ckpt.stat()
    d = json.loads(path.read_text(encoding='utf-8'))
    expected = dict(seed=f['seed'], epoch=f['total_epoch'], model=f['model'], dataset=f['dataset'], betas=f['ema_decay'], scale=config.CFG_SCALE, num_samples=f['num_samples'], sample_steps=f['sample_steps'], solver=f['solver'], sample_size=f['sample_size'], ref_batch=f['ref_batch'], checkpoint=ckpt.name, checkpoint_size=st.st_size, checkpoint_mtime_ns=st.st_mtime_ns)
    if any((d.get(k) != v for k, v in expected.items())):
        raise ValueError(f'CFG result does not match checkpoint/protocol: {path}')
    vals = np.asarray(d['values'], float)
    if vals.shape != (1 + len(f['ema_decay']),) or not np.isfinite(vals).all() or np.any(vals < 0):
        raise ValueError(f'Invalid CFG FID: {path}')
    return vals


def gap_result_path(record):
    return record['path'].parent / 'research' / 'generalization.json'


def read_gap_result(record):
    path, ckpt = (gap_result_path(record), final_checkpoint(record))
    if not path.is_file() or not ckpt.is_file():
        return None
    f, st = (record['cfg'], ckpt.stat())
    d = json.loads(path.read_text(encoding='utf-8'))
    expected = dict(protocol='clean_full_split_ce_v1', seed=f['seed'], epoch=f['total_epoch'], model=f['model'], dataset=f['dataset'], betas=f['ema_decay'], checkpoint=ckpt.name, checkpoint_size=st.st_size, checkpoint_mtime_ns=st.st_mtime_ns, train_count=config.IMAGE_INFO[f['dataset']][3], test_count=10000)
    if any((d.get(k) != v for k, v in expected.items())):
        raise ValueError(f'Generalization result does not match checkpoint/protocol: {path}')
    v = np.array([d['train_loss'], d['test_loss']], float)
    if v.shape != (2, 1 + len(f['ema_decay'])) or not np.isfinite(v).all() or np.any(v < 0):
        raise ValueError(f'Invalid loss data: {path}')
    return v


def read_scalar_trace(path, ema_id):
    if Path(path).suffix == '.npz':
        import sys
        project = config.REPO_ROOT
        if str(project.resolve()) not in sys.path:
            sys.path.insert(0, str(project.resolve()))
        from hooks import load_notebook_data
        a, _, _ = load_notebook_data(path)
        if not np.all(a['ema_id'] == str(ema_id)):
            raise ValueError('Unexpected EMA ID')
        return tuple(a[k] for k in ('update_norm', 'lag_norm', 'beta'))
    with Path(path).open(newline="",encoding="utf-8") as f:
        rows = [r for r in csv.DictReader(f) if r["ema_id"]==str(ema_id)]
    rows.sort(key=lambda r:int(r["step"]))
    if not rows or [int(r["step"]) for r in rows] != list(range(1,len(rows)+1)):
        raise ValueError("Expected complete successful-step history starting at step 1.")
    return tuple(np.array([float(r[k]) for r in rows])
                 for k in ("update_norm","lag_norm","beta"))

