"""Results utilities."""
from . import common
from .common import (
    CHECKS,
    COLORS,
    MAIN_SOURCE_FIGURES,
    SEED_RESULTS,
    THEORY,
    finish,
    mean_curve,
    np,
    plt,
)
from .plot_io import (
    METRIC_SPEC,
    _fingerprint,
    defaultdict,
    scalar_history_stats,
    spectral_endpoints,
)
from .plan import (
    ANCHOR,
    BASE_CASES,
    CFG_SCALE,
    CORE_WORKLOADS,
    CROSS_TRACE_WORKLOADS,
    Counter,
    DATA_ROOT,
    DESIGNS,
    GENERATION_WORKLOADS,
    MNIST_GENERATION_CASES,
    MNIST_GENERATION_WORKLOADS,
    IMAGE_INFO,
    MIN_PAPER_SEEDS,
    PAPER_SEEDS,
    PILOT_CASES,
    PLAN,
    REPO_ROOT,
    RUN_LOG_ROOT,
    SELECTED_DATASETS,
    SELECTED_MODELS,
    TRACE_ANCHORS,
    json,
    math,
    subprocess,
    sys,
    workload,
    workload_label,
    zipfile,
)
from .pipeline import (
    case_matches,
    cli_value,
    npz_data,
    npz_path,
)

from . import pipeline

def panel_grid(n,wide=False):
    cols=1 if n==1 else 2 if n in (2,4) else 3 if n<=9 else 4
    rows=math.ceil(n/cols)
    fig,axs=plt.subplots(rows,cols,figsize=(7.1 if cols==1 else 4.6*cols,4.0*rows+.3),
                         squeeze=False,layout="constrained")
    for ax in axs.flat[n:]: ax.remove()
    return fig,list(axs.flat[:n])

def chunks(items,n=12):
    for i in range(0,len(items),n): yield items[i:i+n]

def metric_domain(task):
    return (0,100) if task=="classification" else (0,np.inf)

def plot_trajectory_panel(ax,d,title):
    task=d["case"]["flags"]["task"]; x=d["epochs"]; y=d["values"]
    mean_curve(ax,x,y[:,:,0],limits=metric_domain(task),color=THEORY,ls="--",label="Online")
    for j,b in enumerate(d["betas"]):
        mean_curve(ax,x,y[:,:,j+1],limits=metric_domain(task),color=COLORS[j%len(COLORS)],label=rf"$\beta={b:g}$")
    ax.set(xlabel="Evaluated epoch",ylabel=METRIC_SPEC[task][1],title=title)
    ax.legend(ncol=2,fontsize=7.5)

def plot_workload_trajectories():
    for task in ("classification","language","generation"):
        data=[pipeline.CASE_DATA[cid] for w,cid in BASE_CASES.items() if w[0]==task and cid in pipeline.CASE_DATA]
        for k,part in enumerate(chunks(data)):
            fig,axs=panel_grid(len(part))
            for j,(ax,d) in enumerate(zip(axs,part)):
                f=d["case"]["flags"]
                plot_trajectory_panel(ax,d,f"({chr(97+j)}) {workload_label(d['case']['workload'])}\nB={f['batch_size']}, LR={f['lr']:g}")
            fig.suptitle(f"REAL LOGS | {task.title()} | baseline workloads"+(" | FID-50k" if task=="generation" else ""))
            finish(fig,f"real_workloads_{task}_{k:02d}")
    # Optional MNIST figures are separate: never pool FID across datasets.
    name = "real_workloads_generation_mnist"
    MAIN_SOURCE_FIGURES.pop(name, None)
    data = [pipeline.CASE_DATA[cid] for cid in MNIST_GENERATION_CASES.values()
            if cid in pipeline.CASE_DATA]
    if data:
        fig, axs = panel_grid(len(data))
        for j, (ax, d) in enumerate(zip(axs, data)):
            f = d["case"]["flags"]
            plot_trajectory_panel(ax, d, f"({chr(97+j)}) {workload_label(d['case']['workload'])}\nB={f['batch_size']}, LR={f['lr']:g}")
        fig.suptitle("REAL LOGS | MNIST | optional generation | FID-50k")
        finish(fig, name)
    # Smoke tests have one seed and no paper figures.
    print("Completed smoke tests:",sum(cid in pipeline.CASE_DATA for cid in PILOT_CASES),"/",len(PILOT_CASES))

def matched_design(d):
    if any(cid not in pipeline.CASE_DATA for _,cid in d["items"]): return None
    ds=[pipeline.CASE_DATA[cid] for _,cid in d["items"]]
    if any(x["seeds"]!=ds[0]["seeds"] or not np.array_equal(x["betas"],ds[0]["betas"]) for x in ds):
        return None
    if d.get("terminal")=="own":
        epochs=[x["case"]["flags"]["total_epoch"] for x in ds]
    else:
        ends={x["case"]["flags"]["total_epoch"] for x in ds}
        if len(ends)!=1: return None
        epochs=[next(iter(ends))]*len(ds)
    if any(t not in x["epochs"] for x,t in zip(ds,epochs)): return None
    vals=[x["values"][:,np.flatnonzero(x["epochs"]==t)[0],:] for x,t in zip(ds,epochs)]
    return ds,epochs,vals

def risk_contrast(task,v):
    # Blue = lower error/PPL/FID. A bounded relative contrast, not a loss theorem.
    r=100-v if task=="classification" else v
    den=r[:,1:]+r[:,[0]]
    return np.divide(r[:,1:]-r[:,[0]],den,out=np.zeros_like(den),where=den>0)

def nominal_epoch_steps(case):
    f=case["flags"]
    if f["task"]=="language" or f["parallel"] or f["grad_accumulation"]!=1: return None
    N=case["subset"] or IMAGE_INFO[f["dataset"]][3]
    return math.ceil(N/f["batch_size"])

def plot_response_panel(ax,d,matched):
    ds,epochs,vals=matched; task=d["workload"][0]; kind=d["kind"]
    h=1/(1-ds[0]["betas"])
    normalize=kind=="batch" and all(nominal_epoch_steps(x["case"]) is not None for x in ds)
    relative=kind=="dataset"
    for j,((label,_),x,v) in enumerate(zip(d["items"],ds,vals)):
        gain=-risk_contrast(task,v) if relative else METRIC_SPEC[task][3]*(v[:,1:]-v[:,[0]])
        xx=h/nominal_epoch_steps(x["case"]) if normalize else h
        mean_curve(ax,xx,gain,color=COLORS[j%len(COLORS)],label=label)
    ax.axhline(0,color=THEORY,ls="--",lw=.9,label="Online baseline")
    if normalize: ax.axvline(1,color=".55",ls=":",lw=.9,label="One nominal epoch")
    ax.set(xscale="log",xlabel="EMA memory / nominal epoch" if normalize else "EMA memory (updates)",
           ylabel="Relative improvement contrast" if relative else METRIC_SPEC[task][2],
           title=workload_label(d["workload"]))
    ax.legend(ncol=2,fontsize=7.5)

def plot_response_groups():
    buckets=defaultdict(list); pending=[]
    for name,d in DESIGNS.items():
        if d["kind"] in ("landscape","optimal_memory","minimax"): continue
        m=matched_design(d)
        if m is None: pending.append(name); continue
        if len(d["items"])<3: continue
        buckets[(d["kind"],d["workload"][0])].append((d,m))
    for (kind,task),items in buckets.items():
        for k,part in enumerate(chunks(items,6)):
            fig,axs=panel_grid(len(part))
            for j,(ax,(d,m)) in enumerate(zip(axs,part)):
                plot_response_panel(ax,d,m)
                ax.set_title(f"({chr(97+j)}) "+ax.get_title())
            note=" | own terminal epochs" if kind=="horizon" else " | matched terminal epoch"
            if kind in ("dataset","conditioning","architecture"): note+=" | descriptive workload comparison"
            if kind=="optimizer": note+=" | fixed LR, not optimizer-tuned"
            fig.suptitle(f"REAL LOGS | {task.title()} | {kind.replace('_',' ').title()}"+note)
            finish(fig,f"real_{kind}_{task}_{k:02d}")
    print("Completed response blocks:",sum(map(len,buckets.values())),"| Waiting:",len(pending))

def plot_unplanned_logs():
    used={r["path"] for x in pipeline.CASE_DATA.values() for r in x["runs"]}
    planned_paths={r["path"] for r in pipeline.REAL_RECORDS if any(case_matches(p,r) for p in PLAN.values())}
    groups=defaultdict(list)
    for r in pipeline.REAL_RECORDS:
        if r["path"] in used or r["path"] in planned_paths: continue
        cfg=r["cfg"]
        if cfg.get("model") not in SELECTED_MODELS[cfg["task"]] or cfg.get("dataset") not in SELECTED_DATASETS[cfg["task"]]: continue
        groups[_fingerprint(cfg)].append(r)
    buckets=defaultdict(list)
    for group in groups.values():
        seeds=[r["cfg"]["seed"] for r in group]; cfg=group[0]["cfg"]
        if len(seeds)<MIN_PAPER_SEEDS or len(set(seeds))!=len(seeds): continue
        if len(cfg["ema_decay"])<2: continue
        ep=sorted(set.intersection(*(set(r["values"]) for r in group)))
        if len(ep)<2 or cfg.get("total_epoch") not in ep: continue
        if cfg["task"]=="language" and any(cfg["total_epoch"] not in r["tests"] for r in group): continue
        data=dict(case={"flags":cfg},epochs=np.array(ep),betas=np.array(cfg["ema_decay"]),
                  values=np.array([[r["values"][t] for t in ep] for r in group]))
        buckets[cfg["task"]].append(data)
    for task,items in buckets.items():
        for k,part in enumerate(chunks(items,6)):
            fig,axs=panel_grid(len(part))
            for j,(ax,d) in enumerate(zip(axs,part)):
                f=d["case"]["flags"]
                plot_trajectory_panel(ax,d,f"({chr(97+j)}) {f['model']} / {f['dataset']}\n{f.get('optim','?')}, B={f.get('batch_size','?')}, LR={f.get('lr','?')}")
            fig.suptitle(f"REAL LOGS | {task.title()} | unplanned configurations (separate)")
            finish(fig,f"real_unplanned_{task}_{k:02d}")

REAL_GRID_OPTIMA=[]
def performance(*, unplanned=False):
    global REAL_GRID_OPTIMA
    REAL_GRID_OPTIMA=[]

    for cid,d in pipeline.CASE_DATA.items():
        if d["case"]["tier"]=="pilot": continue
        f=d["case"]["flags"]; h=np.r_[1.,1/(1-d["betas"])]
        steps=nominal_epoch_steps(d["case"])
        for j,t in enumerate(d["epochs"]):
            v=d["values"][:,j,:]
            score=METRIC_SPEC[f["task"]][3]*v
            opt=h[np.argmax(score,axis=1)]
            pooled=float(h[np.argmax(score.mean(0))])
            REAL_GRID_OPTIMA.append(dict(case_id=cid,epoch=int(t),model=f["model"],dataset=f["dataset"],
                optimizer=f["optim"],pooled_memory=pooled,seed_optima=opt.tolist(),
                upper_grid_edge_fraction=float(np.mean(opt==h[-1])),
                pooled_memory_over_nominal_epoch=pooled/steps if steps is not None else None))

    plot_workload_trajectories()

    plot_response_groups()

    if unplanned: plot_unplanned_logs()


def minimax():
    """Empirical grid optima, not a theoretical minimax or held-out estimate."""
    from .plan import (MINIMAX_CASES, MINIMAX_BASE_BATCH, MINIMAX_BASE_LR,
                       MINIMAX_BASE_EPOCHS, MINIMAX_LR_RATIOS, MINIMAX_HORIZONS)
    from .common import BATCH_GRID

    name = "real_minimax_resnet18"
    MAIN_SOURCE_FIGURES.pop(name, None)
    rows = {}
    for key, cid in MINIMAX_CASES.items():
        d = pipeline.CASE_DATA.get(cid)
        if d is None:
            continue
        f = d["case"]["flags"]
        idx = np.flatnonzero(d["epochs"] == f["total_epoch"])
        if len(idx) != 1:
            continue
        scores = d["values"][:, idx[0], :]
        h = np.r_[1., 1/(1-d["betas"])]
        gain = scores - scores[:, :1]
        mu = gain.mean(0)
        best = int(np.argmax(mu))  # includes online; ties favor shorter memory
        rows[key] = dict(h=h, gain=gain, scores=scores, best=best,
                         steps=nominal_epoch_steps(d["case"])*f["total_epoch"])

    batch_keys = [(B, 1., 1.) for B in BATCH_GRID]
    lr_keys = [(MINIMAX_BASE_BATCH, r, 1.) for r in MINIMAX_LR_RATIOS]
    horizon_keys = [(MINIMAX_BASE_BATCH, 1., r) for r in MINIMAX_HORIZONS]
    required = set(batch_keys + lr_keys + horizon_keys)
    print(f"Empirical minimax grid: {len(rows)}/{len(MINIMAX_CASES)} configurations; "
          f"one-factor slices: {len(required & rows.keys())}/{len(required)}")

    # Fit only uncensored interior EMA optima. Online and boundary optima
    # are still reported, but do not identify an interior power-law optimum.
    fit_keys = [k for k, r in rows.items() if 1 < r["best"] < len(r["h"])-1]
    def features(k):
        B, lr_ratio, _ = k
        return [1., np.log(B/MINIMAX_BASE_BATCH), np.log(lr_ratio),
                np.log(rows[k]["steps"])]
    fit = None
    if len(fit_keys) >= 5:
        X = np.array([features(k) for k in fit_keys])
        y = np.log([rows[k]["h"][rows[k]["best"]] for k in fit_keys])
        if np.linalg.matrix_rank(X) == 4:
            coef = np.linalg.lstsq(X, y, rcond=None)[0]
            fit = dict(intercept=float(coef[0]), batch=float(coef[1]),
                       lr=float(coef[2]), nominal_steps=float(coef[3]),
                       n=len(fit_keys), log_rmse=float(np.sqrt(np.mean((X@coef-y)**2))))

    records = []
    for (B, lr_ratio, horizon), r in rows.items():
        h, gain, best = r["h"], r["gain"], r["best"]
        records.append(dict(batch=B, lr=MINIMAX_BASE_LR*lr_ratio,
                            epochs=int(MINIMAX_BASE_EPOCHS*horizon),
                            nominal_steps=r["steps"], beta_star=float(1-1/h[best]),
                            h_star=float(h[best]), mean_gain=float(gain.mean(0)[best]),
                            improved_betas=(1-1/h[gain.mean(0)>0]).tolist(),
                            betas=(1-1/h).tolist(), seed_top1=r["scores"].tolist()))
    report = dict(protocol="descriptive_test_top1_grid_v1", records=records, fit=fit)
    if pipeline.EXPORT_RUN_MANIFEST:
        RUN_LOG_ROOT.mkdir(parents=True, exist_ok=True)
        (RUN_LOG_ROOT/"real_minimax_resnet18.json").write_text(
            json.dumps(report, indent=2), encoding="utf-8")

    if not required <= rows.keys():
        print("Six-panel figure awaits all three one-factor slices; no missing curves are imputed.")
        return report

    fig, axs = plt.subplots(2, 3, figsize=(15, 8), layout="constrained")
    a, b, c, d, e, f = axs.flat
    for j, key in enumerate(batch_keys):
        r = rows[key]
        mean_curve(a, r["h"], r["gain"], color=COLORS[j%len(COLORS)], label=f"B={key[0]}")
        a.scatter(r["h"][r["best"]], r["gain"].mean(0)[r["best"]],
                  color=COLORS[j%len(COLORS)], marker="x", zorder=5)
    for j, key in enumerate(lr_keys):
        r = rows[key]
        mean_curve(b, r["h"], r["gain"], color=COLORS[j%len(COLORS)], label=f"LR×{key[1]:g}")
    for j, key in enumerate(horizon_keys):
        if key == (MINIMAX_BASE_BATCH, 1., 1.):
            continue
        r = rows[key]
        mean_curve(b, r["h"], r["gain"], color=COLORS[j%len(COLORS)],
                   ls="--", label=f"Epochs×{key[2]:g}")
    for ax, title in [(a, "(a) Batch sweep"), (b, "(b) LR and horizon sweeps")]:
        ax.axhline(0, color=THEORY, ls=":")
        ax.set(xscale="log", xlabel="EMA memory (updates)", ylabel="Top-1 gain (pp)", title=title)
        ax.legend(fontsize=7, ncol=2)

    if fit is not None:
        for j, key in enumerate(batch_keys):
            r = rows[key]
            predicted = np.exp(np.dot(features(key), coef))
            mean_curve(c, r["h"]/predicted, r["gain"], color=COLORS[j%len(COLORS)], label=f"B={key[0]}")
        c.axvline(1, color=THEORY, ls=":")
        c.set(xscale="log", xlabel="Memory / fitted memory", ylabel="Top-1 gain (pp)",
              title="(c) In-sample rescaling")
        c.legend(fontsize=7, ncol=2)
        predicted = np.exp(np.array([features(k) for k in fit_keys])@coef)
        observed = np.array([rows[k]["h"][rows[k]["best"]] for k in fit_keys])
        d.loglog(predicted, observed, "o", ms=4, alpha=.65)
        bounds = [min(predicted.min(), observed.min()), max(predicted.max(), observed.max())]
        d.plot(bounds, bounds, "--", color=THEORY)
        d.set(xlabel="Fitted memory", ylabel="Observed grid optimum",
              title=f"(d) In-sample fit: B {coef[1]:.2f}, LR {coef[2]:.2f}, T {coef[3]:.2f}")
    else:
        for ax, title in [(c, "(c) Rescaling"), (d, "(d) Scaling fit")]:
            ax.set_title(title)
            ax.text(.5, .5, "Insufficient independent\ninterior grid optima",
                    transform=ax.transAxes, ha="center", va="center")
            ax.set_xticks([]); ax.set_yticks([])

    for key in batch_keys:
        r = rows[key]
        good = r["gain"].mean(0) > 0
        e.scatter(np.full(good.sum(), key[0]), r["h"][good], color=COLORS[0], s=22)
        e.scatter(key[0], r["h"][r["best"]], color=COLORS[1], marker="x", s=40)
    e.scatter([], [], color=COLORS[0], label="Positive mean gain")
    e.scatter([], [], color=COLORS[1], marker="x", label="Grid optimum")
    e.set(xscale="log", yscale="log", xlabel="Batch size", ylabel="EMA memory",
          title="(e) Measured improvement points")
    e.legend(fontsize=7)

    for j, (label, beta) in enumerate([("Online", 0.), ("Fixed beta=.99", .99),
                                       ("Fixed beta=.995", .995), ("Grid-best (in-sample)", None)]):
        vals = []
        for key in batch_keys:
            r = rows[key]
            idx = r["best"] if beta is None else int(np.argmin(abs((1-1/r["h"])-beta)))
            vals.append(r["scores"][:, idx])
        mean_curve(f, BATCH_GRID, np.asarray(vals).T, color=COLORS[j], label=label)
    f.set(xscale="log", xlabel="Batch size", ylabel="Test Top-1 (%)",
          title="(f) Descriptive pointwise envelope")
    f.legend(fontsize=7)
    fig.suptitle("REAL LOGS | ResNet18 / CIFAR-10 | descriptive test-set grid analysis")
    finish(fig, name)
    return report


def final_checkpoint(record):
    f=record["cfg"]
    return record["path"].parent/"checkpoints"/f"{f['task']}_{f['model']}_{f['dataset']}_{f['total_epoch']}.pth"

def cfg_result_path(record):
    return record["path"].with_name(f"cfg_fid_scale{CFG_SCALE:g}.json")

def read_cfg_result(record):
    path=cfg_result_path(record); ckpt=final_checkpoint(record)
    if not path.is_file() or not ckpt.is_file(): return None
    f=record["cfg"]; st=ckpt.stat()
    d=json.loads(path.read_text(encoding="utf-8"))
    expected=dict(seed=f["seed"],epoch=f["total_epoch"],model=f["model"],dataset=f["dataset"],
                  betas=f["ema_decay"],scale=CFG_SCALE,num_samples=f["num_samples"],
                  sample_steps=f["sample_steps"],solver=f["solver"],sample_size=f["sample_size"],
                  ref_batch=f["ref_batch"],
                  checkpoint=ckpt.name,checkpoint_size=st.st_size,checkpoint_mtime_ns=st.st_mtime_ns)
    if any(d.get(k)!=v for k,v in expected.items()):
        raise ValueError(f"CFG result does not match checkpoint/protocol: {path}")
    vals=np.asarray(d["values"],float)
    if vals.shape!=(1+len(f["ema_decay"]),) or not np.isfinite(vals).all() or np.any(vals<0):
        raise ValueError(f"Invalid CFG FID: {path}")
    return vals

def cfg_eval_args(case,record):
    f=dict(case["flags"],train=False,eval=True)
    ckpt=final_checkpoint(record)
    argv=[sys.executable,"-m","visualization.cfg_eval","--mqp_cfg_scale",str(CFG_SCALE),
          "--mqp_cfg_output",str(cfg_result_path(record).resolve())]
    for k,v in f.items(): argv+=["--"+k,*cli_value(v)]
    argv+=["--seed",str(record["cfg"]["seed"]),"--data_dir",str(DATA_ROOT.resolve()),
           "--logdir",str(record["path"].parent.resolve()),"--resume",str(ckpt.resolve())]
    return argv

def plot_generation_modes(dataset="cifar10"):
    if dataset == "cifar10":
        workloads, cases = GENERATION_WORKLOADS, BASE_CASES
        name = "real_generation_modes"
    elif dataset == "mnist":
        workloads, cases = MNIST_GENERATION_WORKLOADS, MNIST_GENERATION_CASES
        name = "real_generation_modes_mnist"
    else:
        raise ValueError(f"No planned generation modes for {dataset}")
    MAIN_SOURCE_FIGURES.pop(name, None)
    complete=[]
    for model in dict.fromkeys(w[1] for w in workloads):
        u=cases[workload("generation",model,dataset,False)]
        c=cases[workload("generation",model,dataset,True)]
        if u not in pipeline.CASE_DATA or c not in pipeline.CASE_DATA: continue
        un,co=pipeline.CASE_DATA[u],pipeline.CASE_DATA[c]
        if un["seeds"]!=co["seeds"] or not np.array_equal(un["betas"],co["betas"]): continue
        try: guided=[read_cfg_result(r) for r in co["runs"]]
        except (ValueError,KeyError,OSError,TypeError) as exc:
            print('Invalid CFG:',model,exc); continue
        if any(v is None for v in guided): continue
        complete.append((model,un,co,np.asarray(guided)))
    if not complete:
        print(f"{dataset}: CFG comparison awaits final generation checkpoints and CFG evaluation.")
        return
    fig,axs=panel_grid(len(complete))
    for j,(ax,(model,un,co,gu)) in enumerate(zip(axs,complete)):
        h=np.r_[1.,1/(1-co["betas"])]
        for k,(label,v) in enumerate([("Unconditional",un["values"][:,-1,:]),
                 ("Conditional, no CFG",co["values"][:,-1,:]),(f"Conditional, CFG={CFG_SCALE:g}",gu)]):
            mean_curve(ax,h,v,limits=(0,np.inf),color=COLORS[k],label=label)
        ax.set(xscale="log",xlabel="EMA memory (h=1: online)",ylabel="FID-50k",
               title=f"({chr(97+j)}) {model}")
        ax.legend()
    fig.suptitle(f"REAL LOGS | {dataset.upper()} | final generation modes")
    finish(fig,name)
def generation(*, evaluate=False):
    if evaluate:
        if pipeline.LAUNCH_STAGE=="generation":
            cond_cases=[BASE_CASES[w] for w in GENERATION_WORKLOADS if w[3]]
        elif pipeline.LAUNCH_STAGE=="generation_mnist":
            cond_cases=[MNIST_GENERATION_CASES[w] for w in MNIST_GENERATION_WORKLOADS if w[3]]
        else:
            raise RuntimeError("Select generation or generation_mnist before enabling CFG evaluation.")
        if any(cid not in pipeline.CASE_DATA for cid in cond_cases):
            raise RuntimeError("Complete all conditional generation seeds first.")
        for cid in cond_cases:
            for r in pipeline.CASE_DATA[cid]["runs"]:
                if read_cfg_result(r) is not None: continue
                if not final_checkpoint(r).is_file(): raise FileNotFoundError(final_checkpoint(r))
                subprocess.run(cfg_eval_args(PLAN[cid],r),cwd=REPO_ROOT.resolve(),check=True)
                if read_cfg_result(r) is None: raise RuntimeError("CFG result missing.")
    plot_generation_modes("cifar10")
    plot_generation_modes("mnist")

GAP_BLOCKS = ("architecture_cifar10","optimizer_lenet","batch_lenet","lr_lenet")

GAP_CASES = list(dict.fromkeys(cid for name in GAP_BLOCKS for _,cid in DESIGNS[name]["items"]))
OPTIONAL_GAP_BLOCKS = ("minimax_batch", "minimax_lr", "minimax_horizon")
def gap_result_path(record):
    return record["path"].parent/"research"/"generalization.json"

def read_gap_result(record):
    path, ckpt = gap_result_path(record), final_checkpoint(record)
    if not path.is_file() or not ckpt.is_file(): return None
    f, st = record["cfg"], ckpt.stat()
    d = json.loads(path.read_text(encoding="utf-8"))
    expected = dict(protocol="clean_full_split_ce_v1", seed=f["seed"], epoch=f["total_epoch"],
                    model=f["model"], dataset=f["dataset"], betas=f["ema_decay"],
                    checkpoint=ckpt.name, checkpoint_size=st.st_size, checkpoint_mtime_ns=st.st_mtime_ns,
                    train_count=IMAGE_INFO[f["dataset"]][3], test_count=10000)
    if any(d.get(k)!=v for k,v in expected.items()):
        raise ValueError(f"Generalization result does not match checkpoint/protocol: {path}")
    v = np.array([d["train_loss"],d["test_loss"]],float)
    if v.shape!=(2,1+len(f["ema_decay"])) or not np.isfinite(v).all() or np.any(v<0):
        raise ValueError(f"Invalid loss data: {path}")
    return v

def evaluate_generalization(blocks=GAP_BLOCKS):
    cases = list(dict.fromkeys(cid for name in blocks for _, cid in DESIGNS[name]["items"]))
    for cid in cases:
        if cid not in pipeline.CASE_DATA:
            print("Generalization evaluation awaits matched seeds:",cid,workload_label(PLAN[cid]["workload"]))
            continue
        for record in pipeline.CASE_DATA[cid]["runs"]:
            if read_gap_result(record) is not None: continue
            ckpt = final_checkpoint(record)
            if not ckpt.is_file(): raise FileNotFoundError(ckpt)
            f = dict(PLAN[cid]["flags"], train=False, eval=True, num_workers=0)
            out = gap_result_path(record)
            out.parent.mkdir(parents=True,exist_ok=True)
            argv = [sys.executable,"-m","visualization.generalization_eval","--mqp_gap_output",str(out.resolve())]
            for k,v in f.items(): argv += ["--"+k,*cli_value(v)]
            argv += ["--seed",str(record["cfg"]["seed"]),"--data_dir",str(DATA_ROOT.resolve()),
                     "--logdir",str(record["path"].parent.resolve()),"--resume",str(ckpt.resolve())]
            subprocess.run(argv,cwd=REPO_ROOT.resolve(),check=True)
            if read_gap_result(record) is None: raise RuntimeError("Missing evaluation output.")

def plot_real_generalization(blocks=GAP_BLOCKS):
    for name in blocks:
        MAIN_SOURCE_FIGURES.pop("real_generalization_"+name,None)
        items=DESIGNS[name]["items"]
        complete=[]
        for label,cid in items:
            if cid not in pipeline.CASE_DATA: continue
            d=pipeline.CASE_DATA[cid]
            vals=[read_gap_result(record) for record in d["runs"]]
            if any(v is None for v in vals): continue
            complete.append((label,d,np.asarray(vals)))
        if len(complete)!=len(items):
            print(f"Generalization {name}: {len(complete)}/{len(items)} matched cases; pending.")
            continue
        fig,axs=plt.subplots(2,2,figsize=(11,7.8),layout="constrained")
        for j,(label,d,v) in enumerate(complete):
            h=np.r_[1.,1/(1-d["betas"])]
            train,test=v[:,0,:],v[:,1,:]
            gap=test-train
            np.testing.assert_allclose(test-test[:,:1],train-train[:,:1]+gap-gap[:,:1],atol=1e-12)
            for ax,arr in zip(axs.flat,[gap,train-train[:,:1],gap-gap[:,:1],test-test[:,:1]]):
                mean_curve(ax,h,arr,color=COLORS[j%len(COLORS)],marker="o",ms=3,label=label)
        for k,(ax,title,ylabel) in enumerate(zip(axs.flat,
                ["Signed gap","Empirical risk difference","Generalization-gap difference","Test risk difference"],
                ["Test CE − train CE","Δ train CE","Δ gap","Δ test CE"])):
            ax.axhline(0,color=THEORY,ls="--")
            ax.set(xscale="log",xlabel="EMA memory (1: online)",ylabel=ylabel,title=f"({chr(97+k)}) {title}")
            ax.legend(fontsize=7.5,ncol=2)
        fig.suptitle(f"REAL CHECKPOINTS | {name} | clean full-split cross-entropy")
        finish(fig,"real_generalization_"+name)
def generalization(*, evaluate=False, include_minimax=False):
    blocks = GAP_BLOCKS + OPTIONAL_GAP_BLOCKS if include_minimax else GAP_BLOCKS
    if evaluate:
        evaluate_generalization(blocks)
    plot_real_generalization(blocks)

TRACE_REPORTS={}
TRACE_ERRORS={}
def load_trace_record(record,beta=.99):
    path=npz_path(record)
    if str(path) in TRACE_ERRORS: return None
    try:
        trace, _, meta=npz_data(record)
    except (ValueError,KeyError,TypeError,OSError,EOFError,zipfile.BadZipFile) as e:
        TRACE_ERRORS[str(path)]=str(e)
        print('Unavailable:',path,e)
        return None
    if not np.all(trace['beta']==beta): raise ValueError('Unexpected trace beta')
    u,lag=trace['update_norm'],trace['lag_norm']
    b=np.full(len(u),beta); U,c,E=scalar_history_stats(u,lag,b)
    ratio=np.divide(lag,U,out=np.full_like(lag,np.nan),where=U>0)
    direction=np.divide(2*c,E,out=np.full_like(c,np.nan),where=E>0)
    lo=1/(1+np.sqrt(beta))**2; hi=1/(1-np.sqrt(beta))**2
    tol=1e-9+1e-6*np.maximum(lag,U)
    spec_tol=1e-9+1e-6*np.maximum(2*c,hi*E)
    TRACE_REPORTS[str(path)]=dict(steps=len(u),tracking_violations=int(np.sum(lag>U+tol)),
        spectral_violations=int(np.sum((2*c<lo*E-spec_tol)|(2*c>hi*E+spec_tol))),
        actual_updates_per_epoch=dict(Counter(map(int,trace["epoch"]))),
        max_potential_difference=float(np.max(np.abs(c-trace["historical"]))),
        max_contraction_residual=float(np.max(np.abs(trace["recurrence_residual"]))))
    return np.stack([u,ratio,c,direction])

from functools import lru_cache

def constant_spectral_endpoints(beta,step):
    # Inverse tridiagonal, not a dense history kernel or an asymptotic envelope.
    return spectral_endpoints(np.full(int(step),float(beta)))

def plot_real_scalar_dynamics():
    groups=[]
    for name,d in DESIGNS.items():
        if d["kind"]=="optimizer" and d["workload"] in TRACE_ANCHORS:
            groups.append((name,workload_label(d["workload"]),d["items"]))
    groups.append(("cross_architecture","ResNet / ViT / GPT2",
                   [(workload_label(w),BASE_CASES[w]) for w in CROSS_TRACE_WORKLOADS]))
    beta=.99
    for name,description,items in groups:
        series=[]
        for label,cid in items:
            if cid not in pipeline.CASE_DATA: continue
            rows=[]
            for r in pipeline.CASE_DATA[cid]["runs"]:
                try: v=load_trace_record(r,beta)
                except (ValueError,KeyError,OSError) as exc:
                    print("Invalid trace:",r["path"],exc); v=None
                if v is None: break
                rows.append((r,v))
            if len(rows)==len(PAPER_SEEDS): series.append((label,rows))
        if len(series)!=len(items):
            print("Waiting for all matched three-seed series:",name)
            continue
        T=min(v.shape[1] for _,rows in series for _,v in rows)
        steps=np.unique(np.geomspace(1,T,min(T,250)).astype(int))
        keep=np.ones(len(steps),bool)
        for _,rows in series:
            for _,v in rows: keep &= np.isfinite(v[:,steps-1]).all(0)
        steps=steps[keep]
        if len(steps)<3: continue
        endpoints=np.array([constant_spectral_endpoints(beta,int(t)) for t in steps])
        lower,upper=endpoints.T
        fig,axs=panel_grid(4)
        for j,(label,rows) in enumerate(series):
            a=np.array([v[:,steps-1] for _,v in rows])
            # 2c_t / (lambda_max(M_t) E_t): 1 is the exact C.1 upper bound.
            # No clipping of observations or substitution for zero energy.
            for r,v in rows:
                raw=v[3,steps-1]
                tol_lo=1e-6*np.maximum(np.abs(raw),lower)+1e-9
                tol_hi=1e-6*np.maximum(np.abs(raw),upper)+1e-9
                key=str(npz_path(r))
                TRACE_REPORTS[key].update(exact_spectral_checks=len(steps),
                    exact_spectral_violations=int(np.sum((raw<lower-tol_lo)|(raw>upper+tol_hi))),
                    max_c1_upper_tightness=float(np.max(raw/upper)),
                    exact_checked_through=int(steps[-1]))
            a[:,3,:] /= upper[None,:]
            for k,ax in enumerate(axs):
                mean_curve(ax,steps,a[:,k],positive=bool(k in (0,2,3) and np.all(a[:,k].mean(0)>0)),
                           limits=(0,np.inf),color=COLORS[j%len(COLORS)],label=label)
        axs[1].axhline(1,color=THEORY,ls="--",label="B.1 upper")
        axs[3].axhline(1,color=THEORY,ls="--",label="C.1 exact upper")
        for k,(ax,title,y) in enumerate(zip(axs,
                    ["Actual updates","Tracking tightness","Historical potential","C.1 upper-bound tightness"],
                    ["Update L2 norm","Lag / retained bound",r"$c_t$",r"$2c_t/(\lambda_{\max}(M_t)E_t)$"])):
            ax.set(xscale="log",xlabel="Successful optimizer step",ylabel=y,title=f"({chr(97+k)}) {title}")
            if k in (0,2,3):
                if all(np.all(r["mean"]>0) for r in SEED_RESULTS.get(ax,[])): ax.set_yscale("log")
            ax.legend(ncol=2,fontsize=7.5)
        fig.suptitle(f"REAL GLOBAL SCALARS | {description} | beta=0.99")
        finish(fig,"real_scalar_"+name + ("_exact" if name=="optimizer_lenet" else ""))
    print("Complete real scalar traces:",len(TRACE_REPORTS))

def plot_real_schedule_comparison():
    # Same LeNet/AdamW online run, same three seeds and evaluation epochs.
    # The fixed-beta reference is taken from the ordinary metrics.csv.
    cid=BASE_CASES[ANCHOR]
    if cid not in pipeline.CASE_DATA:
        print("Real EMA schedule comparison awaits the LeNet baseline.")
        return
    d=pipeline.CASE_DATA[cid]; epochs=d["epochs"]
    fixed_index=1+list(d["betas"]).index(.99)
    curves=[]
    for r in d["runs"]:
        path=npz_path(r)
        try:
            _, schedule, _ = npz_data(r)
            if not schedule or not np.array_equal(schedule['schedule_epoch'],epochs):
                raise ValueError('Missing schedule or mismatched evaluation epochs')
            a=np.stack([schedule['schedule_linear_top1'],schedule['schedule_cosine_top1']])
        except (ValueError,KeyError,OSError,TypeError,EOFError,zipfile.BadZipFile) as exc:
            print('Real schedule comparison unavailable:',path,exc)
            return
        curves.append(a)
    if len(curves)!=len(PAPER_SEEDS): return
    curves=np.array(curves)
    fig,ax=plt.subplots(figsize=(7.1,4.5),layout="constrained")
    mean_curve(ax,epochs,d["values"][:,:,0],limits=(0,100),color=THEORY,ls="--",label="Online")
    mean_curve(ax,epochs,d["values"][:,:,fixed_index],limits=(0,100),color=COLORS[0],label="Constant 0.99")
    for j,label in enumerate(["Linear ramp","Cosine ramp"]):
        mean_curve(ax,epochs,curves[:,j,:],limits=(0,100),color=COLORS[j+1],label=label)
    ax.set(xlabel="Evaluated epoch",ylabel="Test Top-1 (%)",title="Actual performance under deterministic EMA schedules")
    ax.legend(ncol=2,fontsize=8)
    fig.suptitle("REAL LOGS | LeNet / MNIST | shared AdamW trajectory")
    finish(fig,"real_ema_schedule_lenet")

def plot_raw_dispersion():
    for name,d in DESIGNS.items():
        if d["kind"]!="optimizer" or d["workload"] not in TRACE_ANCHORS: continue
        series=[]
        for label,cid in d["items"]:
            if cid not in pipeline.CASE_DATA: continue
            rows=[]
            for r in pipeline.CASE_DATA[cid]["runs"]:
                try: v=load_trace_record(r)
                except (ValueError,KeyError,OSError) as exc:
                    print("Invalid trace:",r["path"],exc); v=None
                if v is None: break
                rows.append(v)
            if len(rows)==len(PAPER_SEEDS): series.append((label,rows))
        if len(series)!=len(d["items"]): continue
        T=min(v.shape[1] for _,rows in series for v in rows)
        steps=np.unique(np.geomspace(1,T,min(T,250)).astype(int))
        # Avoid undefined zero-energy ratios; do not fabricate observations.
        keep=np.ones(len(steps),bool)
        for _,rows in series:
            for v in rows: keep &= np.isfinite(v[:,steps-1]).all(0)
        steps=steps[keep]
        if len(steps)<3: continue
        fig,axs=panel_grid(4)
        for j,(label,rows) in enumerate(series):
            a=np.array([v[:,steps-1] for v in rows])
            for k,ax in enumerate(axs):
                mean_curve(ax,steps,a[:,k],positive=bool(k in (0,2,3) and np.all(a[:,k].mean(0)>0)),limits=(0,np.inf),color=COLORS[j%len(COLORS)],label=label)
        beta=.99
        axs[1].axhline(1,color=THEORY,ls="--",label="B.1 upper")
        axs[3].axhline(1/(1+np.sqrt(beta))**2,color=THEORY,ls="--",label="C.1 lower")
        axs[3].axhline(1/(1-np.sqrt(beta))**2,color=THEORY,ls=":",label="C.1 upper")
        for k,(ax,title,y) in enumerate(zip(axs,["Actual updates","Tracking tightness","Historical potential","Directional dispersion"],
                    ["Update L2 norm","Lag / retained bound",r"$c_t$",r"$2c_t/E_t$"])):
            ax.set(xscale="log",xlabel="Successful optimizer step",ylabel=y,title=f"({chr(97+k)}) {title}")
            if k in (0,2,3):
                # Use log only when all observed means are positive.
                if all(np.all(r["mean"]>0) for r in SEED_RESULTS.get(ax,[])): ax.set_yscale("log")
            ax.legend(ncol=2,fontsize=7.5)
        fig.suptitle(f"REAL GLOBAL SCALARS | {workload_label(d['workload'])} | beta=0.99")
        finish(fig,"real_scalar_"+name)
    print("Complete real scalar traces:",len(TRACE_REPORTS))
def scalar_diagnostics():
    global TRACE_REPORTS, TRACE_ERRORS
    TRACE_REPORTS={}

    TRACE_ERRORS={}

    for k in list(MAIN_SOURCE_FIGURES):
        if k.startswith(('real_scalar_', 'real_ema_schedule_')): MAIN_SOURCE_FIGURES.pop(k)

    plot_raw_dispersion()

    plot_real_scalar_dynamics()

    plot_real_schedule_comparison()

paper_cases=[p for p in PLAN.values() if p["stage"] in ("baseline","sweeps","generation")]
def coverage():
    paper_cases=[p for p in PLAN.values() if p["stage"] in ("baseline","sweeps","generation")]
    done_cases=[p for p in paper_cases if p["id"] in pipeline.CASE_DATA]
    for key in ["task","dataset","model","optim","scheduler"]:
        planned={p["flags"][key] for p in paper_cases}
        done={p["flags"][key] for p in done_cases}
        print(f"{key:10s}: completed {len(done)}/{len(planned)} distinct values")
    print("Research cases:",len(done_cases),"/",len(paper_cases))
    optional=[p for p in PLAN.values() if p["stage"]=="minimax"]
    print("Optional minimax cases:",sum(p["id"] in pipeline.CASE_DATA for p in optional),"/",len(optional))
    print("Optional MNIST generation cases:",
          sum(cid in pipeline.CASE_DATA for cid in MNIST_GENERATION_CASES.values()),
          "/", len(MNIST_GENERATION_CASES))
    for stage in ("baseline","sweeps","generation"):
        cases=[p for p in paper_cases if p["stage"]==stage]
        print(f"{stage:12s}: {sum(p['id'] in pipeline.CASE_DATA for p in cases)}/{len(cases)} complete configurations")
    print("Excluded from training: larger model presets and WikiText-103.")
    print("Core workloads completed:",sum(BASE_CASES[w] in pipeline.CASE_DATA for w in CORE_WORKLOADS),"/",len(CORE_WORKLOADS))
    for kind in sorted({d["kind"] for d in DESIGNS.values()}):
        ds=[d for d in DESIGNS.values() if d["kind"]==kind]
        print(f"{kind:16s}: {sum(matched_design(d) is not None for d in ds)}/{len(ds)} complete blocks")
    if pipeline.EXPORT_RUN_MANIFEST:
        (RUN_LOG_ROOT/"case_status.json").write_text(json.dumps(pipeline.CASE_STATUS,indent=2),encoding="utf-8")
        (RUN_LOG_ROOT/"real_grid_optima.json").write_text(json.dumps(REAL_GRID_OPTIMA,indent=2),encoding="utf-8")
        (RUN_LOG_ROOT/"real_scalar_diagnostics.json").write_text(json.dumps(TRACE_REPORTS,indent=2),encoding="utf-8")
        # Preserve final test PPL separately; do not tune on it.
        test_rows=[]
        for cid,d in pipeline.CASE_DATA.items():
            if d["case"]["flags"]["task"]!="language" or d["case"]["tier"]=="pilot": continue
            t=d["case"]["flags"]["total_epoch"]
            test_rows.append(dict(case_id=cid,epoch=t,betas=d["betas"].tolist(),
                seeds=list(d["seeds"]),test_ppl=[r["tests"][t].tolist() for r in d["runs"]]))
        (RUN_LOG_ROOT/"terminal_test_ppl.json").write_text(json.dumps(test_rows,indent=2),encoding="utf-8")

REAL_EXPECTED = {
    'real_workloads_classification_00': 7, 'real_workloads_language_00': 3,
    'real_workloads_generation_00': 4, 'real_optimizer_classification_00': 1,
    'real_batch_classification_00': 1, 'real_lr_classification_00': 1,
    'real_architecture_classification_00': 1, 'real_generation_modes': 2,
    'real_scalar_optimizer_lenet': 4, 'real_scalar_optimizer_lenet_exact': 4,
    'real_scalar_cross_architecture': 4, 'real_ema_schedule_lenet': 1,
    **{'real_generalization_'+name:4 for name in GAP_BLOCKS},
}
def figure_coverage():
    missing=[]
    counts={}
    for group, expected in [('pipeline', REAL_EXPECTED)]:
        good=0
        for name,n in expected.items():
            fig=MAIN_SOURCE_FIGURES.get(name)
            m=0 if fig is None else len(fig.axes)
            if m!=n: missing.append(f'{name}: {m}/{n} axes')
            else: good+=1
        counts[group]=f'{good}/{len(expected)}'
    observed=traced=cfg_count=ramp_count=0
    for case in paper_cases:
        cid=case['id']
        if cid not in pipeline.CASE_DATA:
            missing.append(f"{cid} {workload_label(case['workload'])}: {pipeline.CASE_STATUS[cid]}")
            continue
        for record in pipeline.CASE_DATA[cid]['runs']:
            observed+=1
            if not final_checkpoint(record).is_file():
                missing.append(f"{record['path']}: missing final checkpoint")
            if case['trace']:
                key=str(npz_path(record))
                if not TRACE_REPORTS.get(key,{}).get('exact_spectral_checks'):
                    missing.append(f"{key}: {TRACE_ERRORS.get(key,'no exact checks; check the entire block')}")
                else: traced+=1
            if cid==BASE_CASES[ANCHOR]:
                try:
                    _, s, _=npz_data(record)
                    if not s or not np.array_equal(s['schedule_epoch'],pipeline.CASE_DATA[cid]['epochs']):
                        raise ValueError('Missing or unaligned schedule scores')
                    ramp_count+=1
                except (KeyError, ValueError, OSError, TypeError, EOFError, zipfile.BadZipFile) as exc:
                    missing.append(f"{record['path']}: {exc}")
            if case['flags']['task']=='generation' and case['flags']['class_cond']:
                try:
                    if read_cfg_result(record) is None: raise ValueError('Missing CFG file or checkpoint')
                    cfg_count+=1
                except (KeyError, ValueError, OSError, TypeError) as exc:
                    missing.append(f"{record['path']}: {exc}")
    for k,found,expected in [('runs',observed,69),('traces',traced,27),('schedules',ramp_count,3),('CFG',cfg_count,6)]:
        counts[k]=f'{found}/{expected}'
        if found!=expected: missing.append(f'{k}: {found}/{expected}')
    violations={k:v for k,v in TRACE_REPORTS.items() if any(v.get(m,0) for m in
                ('tracking_violations','spectral_violations','exact_spectral_violations'))}
    return dict(complete=not missing, counts=counts, missing=missing, numerical_flags=violations)

def require_all_figures():
    report=figure_coverage()
    if not report['complete']: raise RuntimeError('\n'.join(report['missing']))
    if report['numerical_flags']: raise RuntimeError('Review numerical flags in TRACE_REPORTS')
    return report['counts']
def audit():
    global FIGURE_AUDIT
    print("Appendix figure groups:",len(MAIN_SOURCE_FIGURES))

    for key,value in CHECKS.items(): print(key,":",value)

    if common.EXPORT_FIGURES:
        common.FIG_DIR.mkdir(exist_ok=True,parents=True)
        seen_figures=set()
        for name,fig in MAIN_SOURCE_FIGURES.items():
            if id(fig) in seen_figures: continue
            seen_figures.add(id(fig))
            rows=[]
            for ai,ax in enumerate(fig.axes):
                for rec in SEED_RESULTS.get(ax,[]):
                    rows.append(dict(panel=ai,title=ax.get_title(),label=rec["label"],
                                     x=rec["x"].tolist(),values=rec["values"].tolist(),
                                     mean=rec["mean"].tolist(),sd=rec["sd"].tolist()))
            if rows:
                (common.FIG_DIR/f"{name}_seed_statistics.json").write_text(json.dumps(rows),encoding="utf-8")

    FIGURE_AUDIT=figure_coverage()

    print('Complete figure inputs:',FIGURE_AUDIT['complete'],FIGURE_AUDIT['counts'])

    print('Numerical flags:',len(FIGURE_AUDIT['numerical_flags']))

    for issue in FIGURE_AUDIT['missing'][:12]: print('PENDING:',issue)

    if len(FIGURE_AUDIT['missing'])>12: print("See FIGURE_AUDIT['missing'] for the full list.")

    if pipeline.EXPORT_RUN_MANIFEST:
        (RUN_LOG_ROOT/'figure_audit.json').write_text(json.dumps(FIGURE_AUDIT,indent=2),encoding='utf-8')

def configure_figures(*, export=False):
    common.configure_figures(export=export, directory=RUN_LOG_ROOT / "figures")
