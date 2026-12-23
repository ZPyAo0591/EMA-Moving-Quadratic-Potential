"""Preview utilities."""
from .common import (
    BETAS,
    Path,
    SEEDS,
    history_stats,
    np,
    report,
)
from .plot_io import (
    METRIC_SPEC,
    check_scalar_trace,
    csv,
    matched_groups,
    plot_pipeline_group,
    read_pipeline_logs,
    scalar_history_stats,
    yaml,
)

import tempfile

def run_cpu_control(root, seeds=SEEDS, epochs=24, batch=32, lr=.12):
    """Actual multi-EMA minibatch SGD, fixed synthetic dataset, no feature hooks."""
    root=Path(root)
    data_rng=np.random.default_rng(2026)
    d=16
    teacher=data_rng.normal(size=d); teacher/=np.linalg.norm(teacher)
    def dataset(n):
        X=data_rng.normal(size=(n,d))
        y=(X@teacher+.65*data_rng.normal(size=n)>0).astype(float)
        return X,y
    X,y=dataset(512); Xtest,ytest=dataset(1024)
    betas=np.asarray(BETAS,float)
    base=METRIC_SPEC["classification"][0]
    scalar_demo=None
    for seed in seeds:
        rng=np.random.default_rng(seed)
        w=rng.normal(0,.08,d); m=np.repeat(w[None,:],len(betas),axis=0)
        history=[w.copy()]; unorm=[]; lnorm=[]
        rows=[]
        for epoch in range(1,epochs+1):
            for idx in np.array_split(rng.permutation(len(X)),len(X)//batch):
                logits=X[idx]@w
                prob=1/(1+np.exp(-np.clip(logits,-40,40)))
                delta=-lr*(X[idx].T@(prob-y[idx]))/len(idx)
                w=w+delta
                m=betas[:,None]*m+(1-betas[:,None])*w
                if seed==0:
                    history.append(w.copy())
                    unorm.append(np.linalg.norm(delta))
                    lnorm.append(np.linalg.norm(m[2]-w)) # beta=.99
            def top1(v):
                return 100*np.mean((Xtest@v>=0)==ytest)
            train_logits=X@w
            row={"epoch":epoch,"train_loss":np.mean(np.logaddexp(0,train_logits)-y*train_logits),
                 "test_loss":np.mean(np.logaddexp(0,Xtest@w)-ytest*(Xtest@w)),
                 "train_metric (top1)":100*np.mean((train_logits>=0)==y),
                 base:top1(w)}
            for b,v in zip(betas,m):
                row[f"{base}_ema_{float(b)}"]=top1(v)
            rows.append(row)
        run=root/"classification"/f"synthetic_linear_seed{seed}"
        run.mkdir(parents=True,exist_ok=True)
        cfg=dict(task="classification",model="Linear classifier (CPU control)",
                 dataset="Synthetic binary data",seed=int(seed),batch_size=batch,
                 lr=lr,epochs=epochs,optimizer="sgd",ema_decay=betas.tolist(),
                 logdir=str(run))
        (run/"config.yaml").write_text(yaml.safe_dump(cfg),encoding="utf-8")
        with (run/"metrics.csv").open("w",newline="",encoding="utf-8") as f:
            writer=csv.DictWriter(f,fieldnames=list(rows[0]))
            writer.writeheader(); writer.writerows(rows)
        if seed==0:
            scalar_demo=(np.asarray(unorm),np.asarray(lnorm),
                         np.full(len(unorm),betas[2]),np.asarray(history))
    return scalar_demo
def cpu_preview():
    print("Running a separate CPU SGD control on synthetic data; not repository results.")
    with tempfile.TemporaryDirectory(prefix="ema_cpu_control_") as tmp:
        scalar_demo=run_cpu_control(tmp)
        demo_groups=matched_groups(read_pipeline_logs(tmp))
        assert len(demo_groups)==1
        plot_pipeline_group(demo_groups[0],origin="CPU SGD CONTROL — synthetic dataset, not repository results",
                            name="08_cpu_control_metrics")
        report("CPU scalar diagnostic",**check_scalar_trace(*scalar_demo[:3]))
        U,c,E=scalar_history_stats(*scalar_demo[:3])
        h=np.unique(np.geomspace(1,len(U),25).astype(int))
        direct=np.array([history_stats(scalar_demo[3][:k+1],scalar_demo[2][:k])[1] for k in h])
        np.testing.assert_allclose(direct,c[h-1],rtol=1e-8,atol=1e-11)
