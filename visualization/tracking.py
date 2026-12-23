"""Tracking utilities."""
from .common import (
    BATCH_GRID,
    COLORS,
    N_SEEDS,
    SEEDS,
    THEORY,
    finish,
    history_stats,
    mean_band,
    mean_curve,
    np,
    panel_expected_potential,
    panel_noise_share,
    panel_tightness,
    plt,
    report,
    seed_rng,
    sweep_group,
)

def tracking_bound():
    sweep_group('B.1 — Tracking bound', [('T', 'beta', 'lag'), ('batch', 'beta', 'lag'), ('beta', 'lr', 'tight'), ('T', 'batch', 'tight')], overrides={('beta', 'lr', 'tight'): panel_tightness})





def historical_potential():
    sweep_group('B.2 — Historical potential', [('T', 'beta', 'potential'), ('lr', 'batch', 'potential'), ('batch', 'beta', 'potential')], overrides={('lr', 'batch', 'potential'): panel_noise_share, ('batch', 'beta', 'potential'): panel_expected_potential})


def fig_a4_b1_b2_unified():
    T=100; t=np.arange(T); u=t/(T-1)
    schedules={"Constant":np.full(T,.95),"Increasing":.82+.16*u,
               "Decreasing":.98-.16*u,"Piecewise":np.where(t<50,.85,.985),
               "Oscillating":.92+.065*np.sin(t/5)}
    fig,ax=plt.subplots(1,2,figsize=(9.2,4.3),layout="constrained")
    max_a=max_b=0.
    for j,(name,b) in enumerate(schedules.items()):
        rows=[]
        for seed in SEEDS:
            rng=seed_rng(21,seed)
            inc=np.c_[.025+.025*np.cos(t/10),.028*np.sin(t/12)]+rng.normal(0,.018,(T,2))
            w=np.vstack([np.zeros(2),np.cumsum(inc,axis=0)])
            m=w[0].copy(); c=0.; U=0.; ratios=[]
            for k in range(T):
                pre=.5*np.sum((m-w[k+1])**2); m=b[k]*m+(1-b[k])*w[k+1]
                post=.5*np.sum((m-w[k+1])**2); c=b[k]*c+(1-b[k])/b[k]*post
                _,cc,ll,bb=history_stats(w[:k+2],b[:k+1])
                max_a=max(max_a,abs(post-b[k]**2*pre)); max_b=max(max_b,abs(c-cc))
                assert ll<=bb+1e-12; ratios.append(ll/bb)
            rows.append(ratios)
        mean_band(ax[0],t+1,rows,limits=(0,1),color=COLORS[j],label=name)
    assert max_a<1e-12 and max_b<1e-12
    report("A.4/B.2 identities",max_contraction_residual=max_a,max_potential_residual=max_b)
    ax[0].axhline(1,color=THEORY,ls="--",label="B.1 upper")
    ax[0].set(title="(a) Schedule-dependent tightness",xlabel="Step",ylabel="Lag / retained bound",ylim=(0,1.05))
    ax[0].legend(fontsize=7.5,ncol=2)
    # One fixed-beta stochastic quadratic control, pooled seeds, one marker and colorbar.
    T=6000; b=.95; H=np.array([1.,5.,20.,40.]); upper=[]; lag=[]
    for seed in SEEDS:
        rng=seed_rng(42,seed); z=np.array([3.,-2.,1.,.8]); m=z.copy(); U=0.
        for k in range(T):
            lr=.025*(.05+.95*.5*(1+np.cos(np.pi*k/T)))
            d=-lr*(H*z+rng.normal(0,.4,len(H))); z=z+d
            m=b*m+(1-b)*z; U=b*(U+np.linalg.norm(d))
            upper.append(U); lag.append(np.linalg.norm(m-z))
    upper,lag=np.array(upper),np.array(lag); assert np.all(lag<=upper+1e-12)
    a=ax[1]; lo=min(lag.min(),upper.min())*.8; hi=max(lag.max(),upper.max())*1.15
    sc=a.scatter(upper,lag,c=np.tile(np.arange(1,T+1),N_SEEDS),cmap="viridis",
                 marker="o",s=3,alpha=.5,linewidths=0,rasterized=True)
    a.plot([lo,hi],[lo,hi],"k--",lw=1,label="B.1 upper")
    a.set(xscale="log",yscale="log",xlim=(lo,hi),ylim=(lo,hi),aspect="equal",
          xlabel=r"Retained bound $U_t$",ylabel=r"Tracking lag $\ell_t$",title=r"(b) Iteration geometry ($\beta=.95$)")
    cax=a.inset_axes([.10,.56,.035,.28]); cb=fig.colorbar(sc,cax=cax)
    cb.set_label("Iteration",fontsize=7); cb.ax.tick_params(labelsize=6)
    a.legend(loc="upper left",fontsize=7)
    report("B.1 dense control",seeds=N_SEEDS,observations=len(lag),max_ratio=np.max(lag/upper))
    fig.suptitle("A.4 / B.1 / B.2 | Pathwise synthetic control")
    finish(fig,"01_geometry_schedules")


def schedules():
    fig_a4_b1_b2_unified()


def adam_Gt_kt(t, G, d, b1=0.9, b2=0.999, eps=1e-4):
    s = np.arange(t + 1)
    a = (1 - b1) * (b1 ** (t - s)) / (1 - b1 ** (t + 1))
    b = (1 - b2) * (b2 ** (t - s)) / (1 - b2 ** (t + 1))
    S = float(np.sum(a * a / b))
    return min(G / eps, np.sqrt(d * S)), (a[-1] + np.sqrt(b[-1]) * min(G / eps, np.sqrt(S))) / eps

def exact_polar(X):
    U, s, Vt = np.linalg.svd(X, full_matrices=False)
    m = s > 1e-15
    return U[:, m] @ Vt[m, :] if np.any(m) else np.zeros_like(X)

def fig_a5_optimizers():
    fig, axs = plt.subplots(1, 3, figsize=(13.0, 3.9), layout="constrained")
    G, p, q = 2.0, 8, 8; d = p * q; T = 40; b1, b2, eps = 0.9, 0.999, 1e-3
    runs=[]
    for seed in SEEDS:
        rng=seed_rng(77,seed)
        grads=rng.normal(size=(T,d)); grads=grads/np.linalg.norm(grads,axis=1,keepdims=True)*G*.9
        mm=np.zeros(d); ma=np.zeros(d); va=np.zeros(d)
        rats={k:[] for k in ["SGD","Momentum","Adam","SignSGD","Muon"]}
        for t,g in enumerate(grads):
            mm=b1*mm+(1-b1)*g; ma=b1*ma+(1-b1)*g; va=b2*va+(1-b2)*g*g
            ua=(ma/(1-b1**(t+1)))/(np.sqrt(va/(1-b2**(t+1)))+eps)
            Gt_a,_=adam_Gt_kt(t,G,d,b1,b2,eps)
            rats["SGD"].append(np.linalg.norm(g)/G)
            rats["Momentum"].append(np.linalg.norm(mm)/(G*(1-b1**(t+1))))
            rats["Adam"].append(np.linalg.norm(ua)/Gt_a)
            rats["SignSGD"].append(np.linalg.norm(np.sign(g))/np.sqrt(d))
            rats["Muon"].append(np.linalg.norm(exact_polar(mm.reshape(p,q)))/np.sqrt(min(p,q)))
        runs.append(rats)
    for i,k in enumerate(["SGD","Momentum","Adam"]):
        mean_curve(axs[0],np.arange(1,T+1),[r[k] for r in runs],
                   limits=(0,1),color=COLORS[i],label=k)
    axs[0].axhline(1.0,color="k",ls="--",lw=1.1,label="Bound (SignSGD / polar Muon)")
    axs[0].set(xlabel="Steps $t$", ylabel=r"$\|u_t\| / G_t$", ylim=(0, 1.12), title="(a) Normalized update norm")

    # (c) Singularity blow-up h -> 0: SignSGD & Muon vs SGD/Mom/Adam
    hs = np.geomspace(1e-5, 1.0, 25); e1 = np.zeros(d); e1[0] = 1.0
    s_sgd, s_mom, s_adm, s_sgn, s_muo = [], [], [], [], []
    for h in hs:
        g1, g2 = h * e1, -h * e1; dg = np.linalg.norm(g1 - g2)
        s_sgd.append(1.0); s_mom.append(1 - b1)
        s_adm.append(np.linalg.norm(g1 / (np.abs(g1) + 1e-2) - g2 / (np.abs(g2) + 1e-2)) / dg)
        s_sgn.append(np.linalg.norm(np.sign(g1) - np.sign(g2)) / dg)
        s_muo.append(np.linalg.norm(exact_polar(((1 - b1) * g1).reshape(p, q)) - exact_polar(((1 - b1) * g2).reshape(p, q))) / dg)
    np.testing.assert_allclose(s_sgn,s_muo,rtol=1e-12)
    for i, (arr, lbl, ls) in enumerate([(s_sgn, "SignSGD / polar Muon", "-"), (s_adm, "Adam (eps=1e-2)", "-"), (s_sgd, "SGD", "-"), (s_mom, "Momentum", "-")]):
        axs[1].loglog(hs,arr,color=[COLORS[3],COLORS[2],COLORS[0],COLORS[1]][i],ls=ls,lw=1.8,label=lbl)
    axs[1].set(xlabel="Perturbation scale $h$", ylabel="Empirical sensitivity", title="(b) Perturbation sensitivity")

    # (d) Update covariance tr(Sigma_{u,t}) across BATCH_GRID for all 5 optimizers
    g_mean=np.random.default_rng(77).normal(size=d)*.2
    opts=["SGD","Momentum","Adam","SignSGD","Muon"]
    v_runs={opt:[] for opt in opts}
    for seed in SEEDS:
        rng2=seed_rng(78,seed)
        z=rng2.normal(size=(80,d))
        vals={opt:[] for opt in opts}
        for B in BATCH_GRID:
            samples=g_mean[None,:]+z/np.sqrt(B)
            updates=[samples,(1-b1)*samples,samples/(np.abs(samples)+1e-2),
                     np.sign(samples),np.array([exact_polar(x.reshape(p,q)).ravel() for x in samples])]
            for opt,U in zip(opts,updates):
                vals[opt].append(np.mean(np.sum((U-U.mean(0,keepdims=True))**2,axis=1)))
        for opt in opts: v_runs[opt].append(vals[opt])
    for i,opt in enumerate(opts):
        mean_curve(axs[2],BATCH_GRID,v_runs[opt],positive=True,color=COLORS[i],label=opt)
    axs[2].set(xscale="log",yscale="log")
    axs[2].set(xlabel="Batch size $B$", ylabel=r"Empirical $\mathrm{tr}(\Sigma_{u,t})$", title="(c) Conditional update variance")


    for ax in axs.flat: ax.legend(fontsize=7.5)
    report("A.5 update norm control", max_normalized_update=max(max(v) for r in runs for v in r.values()))
    assert max(max(v) for r in runs for v in r.values())<=1+1e-9
    finish(fig,"optimizer_sensitivity")


def optimizer_bounds():
    fig_a5_optimizers()
