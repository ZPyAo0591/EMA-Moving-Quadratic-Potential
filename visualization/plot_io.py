"""Plot io utilities."""
from .common import (
    COLORS,
    MIN_REAL_SEEDS,
    Path,
    THEORY,
    finish,
    finite_kernel,
    mean_curve,
    np,
    plt,
    report,
)

import csv
import yaml
from collections import defaultdict

LOG_ROOT = Path("./results")
SHOW_CPU_DEMO_IF_NO_LOGS=False

METRIC_SPEC = {
    "classification": ("test_metric (top1)", "Test Top-1 (%)", "Gain (percentage points)", +1),
    "language": ("val_metric (perplexity)", "Validation perplexity", "PPL reduction", -1),
    "generation": ("metric (fid)", "FID", "FID reduction", -1),
}

def _num(value):
    try:
        return float(value)
    except (TypeError, ValueError):
        return np.nan

def _fingerprint(cfg):
    # Conservative matching: keep every other training/evaluation setting.
    return yaml.safe_dump({k: v for k, v in cfg.items()
                           if k not in {"seed", "logdir", "resume", "timestamp", "flow_time_direction", "input_size", "probe_size"}}, sort_keys=True)

def read_pipeline_logs(root):
    records = []
    for p in sorted(Path(root).rglob("metrics.csv")):
        cfg_path = p.with_name("config.yaml")
        if not cfg_path.is_file():
            continue
        cfg = yaml.safe_load(cfg_path.read_text(encoding="utf-8")) or {}
        task = cfg.get("task")
        if task not in METRIC_SPEC:
            continue
        base, _, _, sign = METRIC_SPEC[task]
        decays = [float(b) for b in (cfg.get("ema_decay") or [])]
        with p.open(newline="", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                online, epoch = _num(row.get(base)), _num(row.get("epoch"))
                if not (np.isfinite(online) and np.isfinite(epoch)):
                    continue
                for b in decays:
                    if not 0 <= b < 1:
                        continue
                    val = _num(row.get(f"{base}_ema_{b}"))
                    if np.isfinite(val):
                        records.append(dict(
                            run=str(p.parent.resolve()), task=task, model=cfg.get("model"),
                            dataset=cfg.get("dataset"), seed=cfg.get("seed"),
                            batch=cfg.get("batch_size"), lr=cfg.get("lr"),
                            epoch=int(epoch), beta=b, online=online, ema=val,
                            gain=sign*(val-online), config=_fingerprint(cfg)))
    return records

def matched_groups(records):
    """Group by all non-seed configuration fields; never pool task metrics."""
    by_config = defaultdict(list)
    for r in records:
        by_config[r["config"]].append(r)
    return [by_config[k] for k in sorted(by_config)]

def group_inventory(groups):
    for i, group in enumerate(groups):
        r = group[0]
        print(f"[{i}] {r['task']} | {r['model']} / {r['dataset']} | "
              f"B={r['batch']}, LR={r['lr']} | "
              f"{len({x['run'] for x in group})} run(s)")

def _matched_arrays(group):
    runs = sorted({r["run"] for r in group})
    per_run = []
    seeds = []
    for run in runs:
        rows = [r for r in group if r["run"] == run]
        seeds.append(rows[0]["seed"])
        keys = [(r["epoch"], r["beta"]) for r in rows]
        if len(set(keys)) != len(keys):
            raise ValueError(f"Duplicate epoch/decay rows in {run}")
        per_run.append(dict(zip(keys, rows)))
    if len(runs) > 1 and (None in seeds or len(set(seeds)) != len(seeds)):
        raise ValueError("Repeated or missing seed: choose distinct runs explicitly.")
    common = set.intersection(*(set(d) for d in per_run))
    if not common:
        raise ValueError("No common evaluated epoch/decay pairs across runs.")
    return per_run, common



def plot_pipeline_group(group,index=0,origin="REAL LOGS",name="08_pipeline_metrics"):
    per_run,common=_matched_arrays(group); n=len(per_run)
    epoch=max(t for t,b in common)
    betas=sorted(b for t,b in common if t==epoch and b>0)
    epochs=sorted({t for t,b in common if all((t,bb) in common for bb in betas)})
    if n<MIN_REAL_SEEDS or len(betas)<2 or len(epochs)<2:
        print(f"Group {index}: waiting for >= {MIN_REAL_SEEDS} distinct seeds, >=2 EMA decays, >=2 complete epochs.")
        return
    r=group[0]; _,metric_label,gain_label,_=METRIC_SPEC[r["task"]]
    def arr(t,b,key): return np.array([d[(t,b)][key] for d in per_run])
    fig,ax=plt.subplots(figsize=(7.1,4.5),layout="constrained")
    online=np.stack([arr(t,betas[0],"online") for t in epochs],axis=1)
    for b in betas:
        np.testing.assert_allclose(np.stack([arr(t,b,"online") for t in epochs],axis=1),online)
    domain=(0,100) if r["task"]=="classification" else (0,np.inf)
    mean_curve(ax,epochs,online,limits=domain,color=THEORY,ls="--",label="Online")
    for j,b in enumerate(betas):
        vals=np.stack([arr(t,b,"ema") for t in epochs],axis=1)
        mean_curve(ax,epochs,vals,limits=domain,color=COLORS[j%len(COLORS)],label=rf"$\beta={b:g}$")
    ax.set(xlabel="Evaluated epoch",ylabel=metric_label,title="Training performance")
    ax.legend(ncol=2,fontsize=8)
    fig.suptitle(f"{origin}\n{r['model']} / {r['dataset']} | B={r['batch']}, LR={r['lr']} | seeds={n}",fontsize=10.5)
    finish(fig,name)


from scipy.linalg import eigh_tridiagonal

def scalar_history_stats(update_norm, lag_norm, beta):
    u, lag, b = map(lambda x: np.asarray(x, dtype=float), (update_norm, lag_norm, beta))
    if not (u.ndim == lag.ndim == b.ndim == 1 and len(u) == len(lag) == len(b) and len(b)>0):
        raise ValueError("Expected equal-length nonempty per-update scalar arrays.")
    if not (np.isfinite(u).all() and np.isfinite(lag).all() and
            np.all(u>=0) and np.all(lag>=0) and np.all((b>0)&(b<1))):
        raise ValueError("Invalid norms or decay; require 0 < beta < 1.")
    U, c, E = np.empty_like(u), np.empty_like(u), np.empty_like(u)
    up = cp = ep = 0.
    for k, (uk, lk, bk) in enumerate(zip(u,lag,b)):
        up = bk*(up+uk)
        cp = bk*cp + (1-bk)/(2*bk)*lk**2
        ep = bk*ep + bk*(1-bk)*uk**2
        U[k],c[k],E[k] = up,cp,ep
    return U,c,E

def spectral_endpoints(beta):
    """Eigenvalues of M from the inverse tridiagonal representation."""
    b = np.asarray(beta,float)
    if len(b)==1:
        return 1.,1.
    rho = np.sqrt(b[:-1]*(1-b[1:])/(1-b[:-1]))
    diag, off = np.r_[1.,1+rho*rho], -rho
    lo = eigh_tridiagonal(diag,off,select="i",select_range=(0,0),eigvals_only=True)[0]
    hi = eigh_tridiagonal(diag,off,select="i",select_range=(len(b)-1,len(b)-1),eigvals_only=True)[0]
    if lo<=0:
        raise FloatingPointError("Numerically singular spectral endpoint.")
    return 1/hi,1/lo

def read_scalar_trace(path, ema_id):
    if Path(path).suffix == '.npz':
        import sys
        project = globals().get('REPO_ROOT', Path('.').resolve())
        if str(project.resolve()) not in sys.path: sys.path.insert(0, str(project.resolve()))
        from hooks import load_notebook_data
        a, _, _ = load_notebook_data(path)
        if not np.all(a['ema_id'] == str(ema_id)): raise ValueError('Unexpected EMA ID')
        return tuple(a[k] for k in ('update_norm', 'lag_norm', 'beta'))
    with Path(path).open(newline="",encoding="utf-8") as f:
        rows = [r for r in csv.DictReader(f) if r["ema_id"]==str(ema_id)]
    rows.sort(key=lambda r:int(r["step"]))
    if not rows or [int(r["step"]) for r in rows] != list(range(1,len(rows)+1)):
        raise ValueError("Expected complete successful-step history starting at step 1.")
    return tuple(np.array([float(r[k]) for r in rows])
                 for k in ("update_norm","lag_norm","beta"))

def check_scalar_trace(update_norm,lag_norm,beta,max_exact_steps=4096):
    u,lag,b=map(lambda x:np.asarray(x,float),(update_norm,lag_norm,beta))
    U,c,E=scalar_history_stats(u,lag,b)
    tol=1e-9+1e-6*np.maximum(lag,U)
    bad_tracking=int(np.sum(lag>U+tol))
    hmax=min(len(b),max_exact_steps)
    hs=np.unique(np.r_[np.geomspace(1,hmax,min(25,hmax)).astype(int),hmax])
    low,high=[],[]
    for h in hs:
        l,r=spectral_endpoints(b[:h]); low.append(l*E[h-1]); high.append(r*E[h-1])
    low,high=np.asarray(low),np.asarray(high); observed=2*c[hs-1]
    eps=1e-9+1e-6*np.maximum(np.abs(observed),np.abs(high))
    bad_spectral=int(np.sum((observed<low-eps)|(observed>high+eps)))
    uniform=None
    if np.all(b==b[0]):
        lo=E/(1+np.sqrt(b[0]))**2; hi=E/(1-np.sqrt(b[0]))**2
        eps=1e-9+1e-6*np.maximum(np.abs(2*c),np.abs(hi))
        uniform=int(np.sum((2*c<lo-eps)|(2*c>hi+eps)))
    return dict(steps=len(b),tracking_violations=bad_tracking,
                exact_spectral_checks=len(hs),exact_spectral_violations=bad_spectral,
                uniform_spectral_violations=uniform,exact_checked_through=hmax)
def check_trace_helpers():
    for b in (np.full(12,.95),np.linspace(.7,.99,12),np.array([.9,.75,.98,.85])):
        eig=np.linalg.eigvalsh(finite_kernel(b)[-1])
        np.testing.assert_allclose(spectral_endpoints(b),eig[[0,-1]],rtol=1e-10)

    SCALAR_TRACE=None  # Path(".../research/scalar_trace.npz") after the real run

    EMA_ID="0.99"

    if SCALAR_TRACE is not None:
        report("Real scalar trace",**check_scalar_trace(*read_scalar_trace(SCALAR_TRACE,EMA_ID)))
    else:
        print("Optional real scalar trace not supplied; no duplicate synthetic validation.")
