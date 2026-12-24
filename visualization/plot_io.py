"""Plot io utilities."""
from .common import (
    COLORS,
    MIN_REAL_SEEDS,
    Path,
    THEORY,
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
    from .data import scan_run_logs

    rows = []
    for record in scan_run_logs([root]):
        cfg = record["cfg"]
        task = cfg["task"]
        sign = METRIC_SPEC[task][3]
        fingerprint = _fingerprint(cfg)
        for epoch, values in record["values"].items():
            for beta, value in zip(cfg["ema_decay"], values[1:]):
                rows.append(dict(
                    run=str(record["path"].parent), task=task,
                    model=cfg["model"], dataset=cfg["dataset"],
                    seed=cfg["seed"], batch=cfg["batch_size"], lr=cfg["lr"],
                    epoch=epoch, beta=float(beta), online=values[0],
                    ema=value, gain=sign * (value - values[0]),
                    config=fingerprint,
                ))
    return rows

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



def pipeline_observations(group, index=0):
    per_run,common=_matched_arrays(group)
    n=len(per_run)
    epoch=max(t for t,b in common)
    betas=sorted(b for t,b in common if t==epoch and b>0)
    epochs=sorted({t for t,b in common if all((t,bb) in common for bb in betas)})
    if n<MIN_REAL_SEEDS or len(betas)<2 or len(epochs)<2:
        print(f"Group {index}: waiting for >= {MIN_REAL_SEEDS} distinct seeds, >=2 EMA decays, >=2 complete epochs.")
        return
    r=group[0]
    _,metric_label,gain_label,_=METRIC_SPEC[r["task"]]
    def arr(t,b,key):
        return np.array([d[(t,b)][key] for d in per_run])
    online=np.stack([arr(t,betas[0],"online") for t in epochs],axis=1)
    for b in betas:
        np.testing.assert_allclose(np.stack([arr(t,b,"online") for t in epochs],axis=1),online)
    values=np.stack([online]+[np.stack([arr(t,b,"ema") for t in epochs],axis=1) for b in betas],axis=2)
    return dict(case=dict(flags=dict(task=r["task"])), epochs=epochs,
                values=values, betas=betas)


def plot_pipeline_group(group, index=0, origin="REAL LOGS", name="08_pipeline_metrics"):
    from .performance import plot_trajectories
    data = pipeline_observations(group, index)
    if data is None:
        return
    r = group[0]
    n = len(data["values"])
    title = f"{origin}\\n{r['model']} / {r['dataset']} | B={r['batch']}, LR={r['lr']} | seeds={n}"
    return plot_trajectories([data], title, name,
                             panel_titles=["Training performance"], figsize=(7.1, 4.5))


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

def check_scalar_trace(update_norm,lag_norm,beta,max_exact_steps=4096):
    u,lag,b=map(lambda x:np.asarray(x,float),(update_norm,lag_norm,beta))
    U,c,E=scalar_history_stats(u,lag,b)
    tol=1e-9+1e-6*np.maximum(lag,U)
    bad_tracking=int(np.sum(lag>U+tol))
    hmax=min(len(b),max_exact_steps)
    hs=np.unique(np.r_[np.geomspace(1,hmax,min(25,hmax)).astype(int),hmax])
    low,high=[],[]
    for h in hs:
        l,r=spectral_endpoints(b[:h])
        low.append(l*E[h-1])
        high.append(r*E[h-1])
    low,high=np.asarray(low),np.asarray(high)
    observed=2*c[hs-1]
    eps=1e-9+1e-6*np.maximum(np.abs(observed),np.abs(high))
    bad_spectral=int(np.sum((observed<low-eps)|(observed>high+eps)))
    uniform=None
    if np.all(b==b[0]):
        lo=E/(1+np.sqrt(b[0]))**2
        hi=E/(1-np.sqrt(b[0]))**2
        eps=1e-9+1e-6*np.maximum(np.abs(2*c),np.abs(hi))
        uniform=int(np.sum((2*c<lo-eps)|(2*c>hi+eps)))
    return dict(steps=len(b),tracking_violations=bad_tracking,
                exact_spectral_checks=len(hs),exact_spectral_violations=bad_spectral,
                uniform_spectral_violations=uniform,exact_checked_through=hmax)

def plot_trajectory_panel(ax,d,title):
    task=d["case"]["flags"]["task"]
    x=d["epochs"]
    y=d["values"]
    mean_curve(ax,x,y[:,:,0],limits=((0,100) if task=="classification" else (0,np.inf)),color=THEORY,ls="--",label="Online")
    for j,b in enumerate(d["betas"]):
        mean_curve(ax,x,y[:,:,j+1],limits=((0,100) if task=="classification" else (0,np.inf)),color=COLORS[j%len(COLORS)],label=rf"$\beta={b:g}$")
    ax.set(xlabel="Evaluated epoch",ylabel=METRIC_SPEC[task][1],title=title)
    ax.legend(ncol=2,fontsize=7.5)

