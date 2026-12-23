"""Generalization utilities."""
from .common import (
    BASE,
    BETAS,
    COLORS,
    GRIDS,
    LABELS,
    N_SEEDS,
    SEEDS,
    THEORY,
    finish,
    finite_kernel,
    mean_band,
    mean_curve,
    np,
    plt,
    qweights,
    report,
    retained_response,
    seed_rng,
    sweep_group,
)

def perturbation_memory():
    sweep_group('D.4 — Perturbation memory', [('N', 'beta', 'paired'), ('T', 'beta', 'paired'), ('beta', 'r', 'paired'), ('batch', 'beta', 'paired')], overrides={})





def propagation():
    sweep_group('D.5 — Propagation and cancellation', [('T', 'beta', 'propagation'), ('r', 'beta', 'propagation'), ('T', 'beta', 'cancel'), ('beta', 'r', 'cancel')], overrides={})


def fig_d4_d5_unified():
    fig, axs = plt.subplots(2, 2, figsize=(10.8, 7.5), layout="constrained")
    x = np.arange(1, 201)
    for j in range(3):
        for bi, b in enumerate([.9, .95, .99, .995, .999]):
            vals = []
            for seed in SEEDS:
                rng = np.random.default_rng(seed)
                d = rng.normal(size=(len(x), 4)) * .02 + np.array([j * .015, 0, 0, 0])
                avg = np.zeros(4); second = 0.; ratio = []
                for v in d:
                    avg = b * avg + (1 - b) * v; second = b * second + (1 - b) * np.dot(v, v)
                    ratio.append(1 - np.dot(avg, avg) / second)
                vals.append(ratio)
            mean_band(axs.flat[j], x, vals, color=COLORS[bi], label=rf"$\beta={b}$")
        axs.flat[j].set(title=["(a) Centered influence", "(b) Mixed influence", "(c) Persistent influence"][j],
                      xlabel="Optimizer steps", ylabel="Cancellation fraction", ylim=(0, 1.05))

    # (d) Eq. (D.53) Single-exposure crossover age k*
    T_c = 150; ages = np.arange(80); r_fix = 0.92
    for bi, b in enumerate([.85, .92, .96, .99]):
        q = qweights(b, T_c); H = np.zeros(T_c); H[-1] = q[-1]
        for s in range(T_c - 2, -1, -1): H[s] = q[s + 1] + r_fix * H[s + 1]
        rat = H[::-1][:80] / (r_fix ** ages)
        axs.flat[3].semilogy(ages, rat, color=COLORS[bi], lw=1.8, label=rf"$\beta={b}$")
    axs.flat[3].axhline(1.0, color="k", ls="--", lw=1.0)
    axs.flat[3].set(xlabel="Exposure age $k=T-1-s$", ylabel=r"$H_{T,s}(r)/r^k$", ylim=(5e-3, 1e2),
                  title="(d) Eq. (D.53) Single-Exposure Crossover $k^\\star$")


    for ax in axs.flat: ax.legend(fontsize=7.5,ncol=2)
    fig.suptitle("D.4–D.5 | Temporal cancellation and crossover")
    finish(fig,"04b_cancellation_crossover")


def temporal_cancellation():
    fig_d4_d5_unified()


def paired_scalar(N=64,B=8,T=128,S=384,alpha=.2,seed=82):
    rng=np.random.default_rng(seed); y=rng.choice([-1.,1.],(S,N)); yp=rng.choice([-1.,1.],(S,N)); idx=rng.integers(N,size=(T,S,B)); row=np.arange(S)[:,None]
    w=np.zeros(S); e=np.zeros((S,N)); hist=[w.copy()]; eh=[e.copy()]
    for t in range(T):
        w=(1-alpha)*w+alpha*y[row,idx[t]].mean(1); e*=1-alpha; np.add.at(e,(row,idx[t]),alpha/B)
        hist.append(w.copy()); eh.append(e.copy())
    W=np.stack(hist,axis=1); E=np.stack(eh,axis=1); d=E*(y-yp)[:,None,:]
    np.testing.assert_allclose(W,np.einsum('stn,sn->st',E,y),atol=1e-12)
    return W,d,E,y

def paired_experiment(B,N=64):
    T,S,alpha=128,384,.2
    r=1-alpha; A=G=2.; lam=1.; loss_cap=2.; delta=eta=.05
    betas=np.array(BETAS); mem=1/(1-betas)
    ms=[]; ds=[]; gp=[]; obs=[]; d50=[]; d50th=[]; upper=[]; expected=[]; hp=[]
    max_jensen=max_exp=0.
    for si,seed in enumerate(SEEDS):
        W,d,E,y=paired_scalar(N,B,T,S,alpha,seed=int(seed_rng(82,seed,B,N).integers(2**31)))
        rng=seed_rng(71,seed,B,N); noise=rng.choice([-1.,1.],(2048,T))*np.sqrt(.3/N); zeta=.7
        mrow=[]; drow=[]; grow=[]; orow=[]; vrow=[]
        for b in betas:
            q=qweights(b,T); H=retained_response(q,r); avg=W@q
            dm=np.einsum("t,stn->sn",q,d); exp=np.einsum("t,stn->sn",q,E)
            sec=np.einsum("t,stn->sn",q,d*d)
            assert np.all(dm*dm<=sec+1e-12) and np.all(np.abs(dm)<=2*exp+1e-12)
            max_jensen=max(max_jensen,np.max(dm*dm/np.maximum(sec,1e-30)))
            max_exp=max(max_exp,np.max(np.abs(dm)/np.maximum(2*exp,1e-30)))
            mrow.append(np.mean(dm*dm)); drow.append(np.mean(sec))
            gap=avg*y.mean(1); grow.append(gap.mean()); orow.append(np.abs(gap))
            vv=(zeta/N*H.sum()+noise@H)**2; vrow.append(vv.mean())
            if si==0:
                upper.append(A*np.sqrt(2*alpha**2*((H.sum()/N)**2+(1-1/N)/(N*B)*(H@H))))
                expected.append(2*A*alpha*G*H.sum()/N)
                p=np.log(np.e**2/delta); q2=q[1:]@q[1:]
                hp.append(336*A*G*p/lam*np.sqrt(1/N**2+min(alpha*lam,q2)/(N*B)*(1+np.sqrt(np.log(1/eta)))**2)+loss_cap*np.sqrt(p/N)+2*loss_cap*p/N)
                d50th.append((zeta/N*H.sum())**2+.3/N*(H@H))
        ms.append(mrow); ds.append(drow); gp.append(grow); obs.append(orow); d50.append(vrow)
    report(f"D.4/D.5 N={N}, B={B}",seeds=N_SEEDS,datasets_per_seed=S,max_Jensen_ratio=max_jensen,
           max_exposure_ratio=max_exp,D50_max_relative_MC_error=np.max(np.abs(np.mean(d50,axis=0)/d50th-1)))
    return dict(N=N,B=B,T=T,S=S,betas=betas,mem=mem,ms=np.array(ms),ds=np.array(ds),
                upper=np.array(upper),expected=np.array(expected),gp=np.array(gp),
                hp=np.array(hp),obs=np.array(obs),delta=delta,eta=eta,loss_cap=loss_cap)

def fig_high_probability(data, PAIRED):
    fig,axs=plt.subplots(2,2,figsize=(11.0,7.8),layout="constrained")
    a=axs.flat[0]; ax=axs.ravel()[1:]
    for j,(B,d) in enumerate(PAIRED.items()):
        mean_band(a,d["mem"],d["ms"]/d["ds"],positive=True,limits=(0,1),color=COLORS[j],label=f"B={B}")
    a.axhline(1,color=THEORY,ls="--",label="D.40 upper")
    a.set(xscale="log",yscale="log",title="(a) Temporal cancellation",xlabel="EMA memory",ylabel="EMA / historical squared influence")
    a.legend()
    for j,(N,d) in enumerate(data.items()):
        col=COLORS[j]; mem=d["mem"]
        mean_curve(ax[0],mem,d["gp"],color=col,label=f"N={N}")
        # Show the tighter of the two inherited signed expectation bounds.
        bd=np.minimum(d["upper"],d["expected"])
        ax[0].plot(mem,bd,"--",color=col,lw=1); ax[0].plot(mem,-bd,"--",color=col,lw=1)
        mean_curve(ax[2],mem,np.quantile(d["obs"],.9,axis=2),positive=True,color=col,label=f"N={N}")
        ax[2].plot(mem,d["hp"],"--",color=col,lw=1)
        counts=np.sum(d["obs"]>d["hp"][None,:,None],axis=(0,2))
        report(f"D.87 N={N}, B=8",trials_per_decay=N_SEEDS*d["S"],violations=counts.tolist(),
               vacuous_configs=int(np.sum(d["hp"]>d["loss_cap"])))
    ax[0].plot([],[],"k--",label="Tighter expectation limit")
    ax[0].axhline(0,color=".6",lw=.8)
    ax[0].set(xscale="log",title="(b) Expected signed gap",xlabel="EMA memory",ylabel="Generalization gap")
    ax[0].legend(fontsize=7.5)
    # Exact empirical survival values on the union of observed thresholds;
    # zeros are omitted on log axes, not replaced with artificial probabilities.
    d=data[64]; S=d["S"]
    for j,idx in enumerate([0,2,4,6]):
        vals=d["obs"][:,idx,:]/d["hp"][idx]
        grid=np.unique(vals[vals>0])
        tails=np.array([1-np.searchsorted(np.sort(row),grid,side="left")/S for row in vals])
        keep=tails.mean(0)>0
        mean_curve(ax[1],grid[keep],tails[:,keep],positive=True,limits=(0,1),
                   color=COLORS[j],label=rf"$\beta={d['betas'][idx]:g}$",drawstyle="steps-pre")
    ax[1].axvline(1,color=THEORY,ls="--",label="D.87 threshold")
    ax[1].scatter([1],[d["delta"]+d["eta"]],s=20,marker="o",color=THEORY,label="Failure limit")
    ax[1].set(xscale="log",yscale="log",ylim=(.7/(N_SEEDS*S),1.1),title="(c) Empirical tail (N=64, B=8)",
              xlabel="Absolute gap / D.87 bound",ylabel="Empirical tail probability")
    ax[1].legend(fontsize=7,loc="lower left")
    ax[2].plot([],[],"k--",label="D.87 bound")
    ax[2].axhline(d["loss_cap"],color=".5",ls=":",label="Trivial loss-range bound")
    ax[2].set(xscale="log",yscale="log",title="(d) Absolute bound tightness",xlabel="EMA memory",
              ylabel="90th percentile of |gap| / absolute bound (same units)")
    ax[2].set_ylabel("Absolute generalization gap")
    ax[2].legend(fontsize=7.5)
    finish(fig,"05_paired_sgd")


def paired_sgd():
    PAIRED={B:paired_experiment(B) for B in [8,16,32]}

    GAP_DATA={64:PAIRED[8],128:paired_experiment(8,N=128),256:paired_experiment(8,N=256)}

    fig_high_probability(GAP_DATA, PAIRED)


def fig_generalization_mechanisms():
    """D.53, D.59 and D.62–D.65: exact scalar controls and independent-dataset SGD."""
    N, r, S = 64, .8, 8192
    betas = np.array([0., .9, .99, .999])
    labels = ["Online", r"$\beta=0.9$", r"$\beta=0.99$", r"$\beta=0.999$"]
    colors = [THEORY, *COLORS[:3]]
    sample_horizons = np.array([1, 4, 16, 64, 256, 1024, 4096])
    horizons = np.unique(np.r_[np.geomspace(1, 4096, 65).astype(int), sample_horizons])
    exact_gap = np.empty((len(betas), len(horizons)))
    exact_risk = np.empty_like(exact_gap)
    for j, b in enumerate(betas):
        for k, T in enumerate(horizons):
            q = qweights(b, T)
            rho = q @ r**np.arange(T+1)
            H = retained_response(q, r)
            exact_gap[j,k] = 1-rho  # N gamma, sigma^2=1
            exact_risk[j,k] = .5*((1-rho)**2/N+(1-r)**2*(1-1/N)*(H@H))
    # Each row is a fresh iid Rademacher dataset. Conditional on its mean,
    # Bernoulli draws below are exactly uniform-index SGD with replacement (B=1).
    # Same datasets and sampled observations for online and every EMA.
    gaps, risks = [], []
    for seed in SEEDS:
        rng = seed_rng(941, seed, N)
        p = rng.binomial(N, .5, size=S)/N
        dataset_mean = 2*p-1
        w = np.zeros(S)
        m = np.zeros((len(betas), S))
        g, risk = [], []
        for t in range(1, int(sample_horizons[-1])+1):
            z = 2*(rng.random(S)<p)-1
            w = r*w+(1-r)*z
            m = betas[:,None]*m+(1-betas[:,None])*w
            if t in sample_horizons:
                g.append(N*np.mean(m*dataset_mean, axis=1))
                risk.append(.5*np.mean(m*m, axis=1))
        gaps.append(np.stack(g, axis=1))
        risks.append(np.stack(risk, axis=1))
    gaps, risks = np.array(gaps), np.array(risks)
    fig, axs = plt.subplots(2,2,figsize=(11,7.8),layout="constrained")
    a,b,c,d = axs.ravel()

    # D.59 equality construction: compare the persistent and centered terms,
    # normalized by their respective online terms, not by a changing denominator.
    memory = np.geomspace(1, 1000, 65)
    T = 4096
    H0 = retained_response(qweights(0., T), r)
    persistent, centered = [], []
    for h in memory:
        H = retained_response(qweights(1-1/h, T), r)
        persistent.append((H.sum()/H0.sum())**2)
        centered.append((H@H)/(H0@H0))
    a.plot(memory,persistent,color=COLORS[1],label="Persistent term")
    a.plot(memory,centered,color=COLORS[0],label="Centered term")
    a.axhline(1,color=THEORY,ls="--",label="Online")
    a.set(xscale="log",yscale="log",xlabel="EMA memory",ylabel="Term / online term",
          title="(a) Persistent vs. centered influence (D.59)")

    # D.53: old exposures may be amplified relative to the online response.
    ages = np.arange(80)
    for j, decay in enumerate([.85,.92,.96,.99]):
        H = retained_response(qweights(decay,150),.92)
        b.plot(ages,H[::-1][:len(ages)]/.92**ages,color=COLORS[j],label=rf"$\beta={decay:g}$")
    b.axhline(1,color=THEORY,ls="--",label="Online")
    b.set(yscale="log",xlabel="Exposure age",ylabel=r"$H_{T,s}(r)/r^{T-1-s}$",
          title="(b) Single-exposure crossover (D.53)")

    for j,label in enumerate(labels):
        for ax,exact,observed in [(c,exact_gap,gaps),(d,exact_risk,risks)]:
            ax.plot(horizons,exact[j],color=colors[j],ls="--",lw=1.2)
            mean_curve(ax,sample_horizons,observed[:,j,:],color=colors[j],
                       marker="o",ms=3,lw=1,label=label)
    c.axhline(1,color=".5",ls=":",label=r"Common limit $N\gamma=1$")
    c.set(xscale="log",xlabel="Optimizer steps",ylabel=r"$N\,\mathbb{E}[L_P-L_S]$",
          title="(c) Expected signed gap (D.64)")
    d.axhline(1/(2*N),color=".5",ls=":",label="Dataset variance floor")
    d.set(xscale="log",xlabel="Optimizer steps",ylabel="Population excess risk",
          title="(d) Population risk (D.62–D.65)")
    d.plot([],[],"k--",label="Exact prediction")
    for ax in axs.flat: ax.legend(fontsize=7.5)
    fig.suptitle("Finite-time generalization: retained dependence and risk gain")
    k = np.searchsorted(horizons,sample_horizons)
    report("D.62–D.65", datasets_per_seed=S, seeds=N_SEEDS, batch=1, N=N, r=r,
           terminal_exact_gap=exact_gap[:,-1].tolist(),
           terminal_exact_risk=exact_risk[:,-1].tolist(),
           terminal_MC_gap=gaps[:,:,-1].mean(0).tolist(),
           terminal_MC_risk=risks[:,:,-1].mean(0).tolist(),
           max_gap_absolute_MC_error=float(np.max(np.abs(gaps.mean(0)-exact_gap[:,k]))),
           max_risk_absolute_MC_error=float(np.max(np.abs(risks.mean(0)-exact_risk[:,k]))))
    finish(fig,"05b_generalization_mechanisms")


def generalization_mechanisms():
    fig_generalization_mechanisms()


GEN_SWEEP_AXES = ("N","batch","lr","T")

GEN_SWEEP_BETAS = np.asarray(BETAS)

GEN_SWEEP_COLORS = plt.get_cmap("tab10").colors[:len(GEN_SWEEP_BETAS)]

GEN_SWEEP_S = 384  # same independent-dataset budget as paired_scalar

GEN_SWEEP_CACHE = {}

def generalization_sweep_point(N,B,alpha,T):
    key=(int(N),int(B),float(alpha),int(T))
    if key in GEN_SWEEP_CACHE: return GEN_SWEEP_CACHE[key]
    N,B,alpha,T=key
    r=1-alpha
    betas=np.r_[0.,GEN_SWEEP_BETAS]
    exact=[]; hp=[]
    p=np.log(np.e**2/.05)
    for beta in betas:
        q=qweights(beta,T)
        rho=q@r**np.arange(T+1)
        H=retained_response(q,r)
        gap=(1-rho)/N
        risk=.5*((1-rho)**2/N+alpha**2*(1-1/N)/B*(H@H))
        exact.append((gap,risk))
        hp.append(336*4*p*np.sqrt(1/N**2+min(alpha,q[1:]@q[1:])/(N*B)*
                   (1+np.sqrt(np.log(1/.05)))**2)+2*np.sqrt(p/N)+4*p/N)
    exact=np.asarray(exact)
    obs=[]; tails=[]; violations=[]
    for seed in SEEDS:
        rng=seed_rng(942,seed,N,B,int(round(alpha*1e8)),T)
        # Rademacher datasets are represented exactly by their number of +1 labels.
        pS=rng.binomial(N,.5,size=GEN_SWEEP_S)/N
        ybar=2*pS-1
        w=np.zeros(GEN_SWEEP_S)
        m=np.zeros((len(betas),GEN_SWEEP_S))
        for t in range(T):
            z=2*rng.binomial(B,pS)/B-1
            w=r*w+alpha*z
            m=betas[:,None]*m+(1-betas[:,None])*w
        gaps=m*ybar
        obs.append(np.stack([np.mean(gaps,axis=1),.5*np.mean(m*m,axis=1)],axis=-1))
        tails.append(np.quantile(np.abs(gaps),.9,axis=1))
        violations.append(np.sum(np.abs(gaps)>np.asarray(hp)[:,None],axis=1))
    obs=np.asarray(obs)
    assert np.all(exact[1:,0]<=exact[0,0]+1e-14)
    GEN_SWEEP_CACHE[key]=(exact,obs,np.asarray(hp),np.asarray(tails),np.asarray(violations))
    return GEN_SWEEP_CACHE[key]

def fig_generalization_sweeps():
    fig,axs=plt.subplots(2,4,figsize=(17,7.5),layout="constrained")
    fig2,axs2=plt.subplots(2,4,figsize=(17,7.5),layout="constrained")
    for k,x in enumerate(GEN_SWEEP_AXES):
        xs=GRIDS[x]
        records=[]
        for v in xs:
            p={**BASE,x:float(v)}
            records.append(generalization_sweep_point(p["N"],p["batch"],p["lr"],p["T"]))
        exact=np.stack([r[0] for r in records]) # x, beta, metric
        obs=np.stack([r[1] for r in records]) # x, seed, beta, metric
        hp=np.stack([r[2] for r in records])
        tail=np.stack([r[3] for r in records])
        a,b=axs[:,k]; c,d=axs2[:,k]
        for j,beta in enumerate(GEN_SWEEP_BETAS,1):
            col=GEN_SWEEP_COLORS[j-1]
            label=rf"$\beta={beta:g}$"
            for ax,metric in [(a,0),(b,1)]:
                ref=exact[:,j,metric]/exact[:,0,metric]
                val=(obs[:,:,j,metric]/exact[:,0,metric,None]).T
                ax.plot(xs,ref,color=col,ls="--",lw=1.2,label=label)
                mean_curve(ax,xs,val,color=col,marker="o",ms=2.5,ls="none",label="_nolegend_")
            c.plot(xs,hp[:,j]/2,color=col,marker="o",ms=3,label=label)
            mean_curve(d,xs,(tail[:,:,j]/hp[:,j,None]).T,color=col,marker="o",ms=2.5,label=label)
        for ax in (a,b,c,d):
            ax.set_xscale("log"); ax.set_xlabel(LABELS[x])
            if ax is not d: ax.axhline(1,color=THEORY,ls=":",lw=1.1)
        a.set(title=f"({chr(97+k)}) {LABELS[x]}",ylabel="Expected gap / exact online" if k==0 else "")
        b.set(title=f"({chr(101+k)}) {LABELS[x]}",ylabel="Population excess risk / exact online" if k==0 else "")
        c.set(title=f"({chr(97+k)}) {LABELS[x]}",ylabel="D.87 bound / loss range",yscale="log")
        # Gap ratio is independent of N and B; curves across these axes are
        # intentionally horizontal in the exact prediction, not omitted.
        d.set(title=f"({chr(101+k)}) {LABELS[x]}",ylabel="90th percentile |gap| / D.87 bound" if k==0 else "",yscale="log")
        if k==0: c.legend(fontsize=7,ncol=2)
    handles,labels=axs[0,0].get_legend_handles_labels()
    from matplotlib.lines import Line2D
    handles += [Line2D([],[],color="k",ls="--"),Line2D([],[],color="k",marker="o",ls="none")]
    labels += ["Exact ratio","MC mean ± SD"]
    fig.legend(handles,labels,loc="outside upper center",ncol=9,fontsize=8)
    fig.suptitle("D.62–D.65 | Generalization and risk sensitivity (minibatch extension)")
    fig2.suptitle("D.87 | Non-vacuity across the original hyperparameter grids\nBelow 1: tighter than the trivial loss-range bound")
    report("Generalization sweep",unique_configs=len(GEN_SWEEP_CACHE),decays=GEN_SWEEP_BETAS.tolist(),
           datasets_per_seed=GEN_SWEEP_S,seeds=N_SEEDS,
           bound_nonvacuous=int(sum(np.sum(v[2][1:]<2) for v in GEN_SWEEP_CACHE.values())),
           bound_total=len(GEN_SWEEP_CACHE)*len(GEN_SWEEP_BETAS),
           empirical_violations=int(sum(v[4][:,1:].sum() for v in GEN_SWEEP_CACHE.values())))
    finish(fig,"05c_generalization_sweeps")
    finish(fig2,"05d_bound_sweeps")


def generalization_sweeps():
    fig_generalization_sweeps()





def dataset_variance():
    sweep_group('D.6 — Dataset variance', [('N', 'beta', 'dataset'), ('T', 'beta', 'dataset'), ('N', 'T', 'dataset')], overrides={})





def retained_exposure():
    sweep_group('D.7 — Retained exposure', [('r', 'beta', 'exposure'), ('T', 'beta', 'exposure'), ('T', 'r', 'exposure')], overrides={})


def fig_d6_d7_sharpness_and_rr():
    fig, axs = plt.subplots(1, 3, figsize=(14,4.5), layout="constrained")
    axs=axs.ravel()
    # (b) Exhaustive Rademacher datasets and independent replacement copies.
    # For Rademacher, an independent replacement equals the original half the time.
    Ns=np.arange(2,9); q=qweights(.96,40); g=1-np.exp(-np.arange(41)/8)
    for kind,marker,col in [('Additive','s',COLORS[1]),('Full interaction','o',COLORS[0]),('Mixed','D',COLORS[2])]:
        vals=[]
        for N in Ns:
            ids=np.arange(2**N); Z=2*((ids[:,None]>>np.arange(N))&1)-1
            f=Z.sum(1)/np.sqrt(N) if kind=='Additive' else Z.prod(1) if kind=='Full interaction' else .7*Z.sum(1)/np.sqrt(N)+.3*Z.prod(1)
            W=f[:,None]*g; Wema=W@q; reduction=q@W.var(0)-Wema.var()
            psi=0.
            for i in range(N):
                d=W-W[ids^(1<<i)]; de=d@q
                psi+=.25*np.mean((d*d)@q-de*de)
            vals.append(reduction/psi)
            assert 1/N-1e-12<=vals[-1]<=1+1e-12
        axs[0].scatter(Ns,vals,marker='o',color=col,s=32,label=kind,zorder=5)
    axs[0].plot(Ns,1/Ns,'k--',label='D.68 lower 1/N'); axs[0].axhline(1,color='k',ls=':',label='D.68 upper 1')
    axs[0].set(xlabel='Dataset size N',ylabel='Reduction / sum of influences',title='(a) Exact dataset sharpness',ylim=(0,1.08))


    # (e) Lemma E.12 (IID) vs Lemma E.13 (Random Reshuffling)
    N_rr,ep=64,6; n_st=N_rr*ep
    b_rr=np.array([.8,.9,.95,.98,.99,.995,.999]); m_rr=1/(1-b_rr)
    for j,r_rr in enumerate([.5,.9,.99]):
        ratios=[]; exact=[]; iid_b=[]; rr_b=[]; iid_means=[]; rr_means=[]
        for si,seed in enumerate(SEEDS):
            rng=seed_rng(500,seed,j)
            iid_ids=rng.integers(N_rr,size=(50,n_st))
            rr_ids=np.array([[rng.permutation(N_rr) for _ in range(ep)] for _ in range(50)])
            row=[]; im=[]; rm=[]
            for bv in b_rr:
                a=retained_response(qweights(bv,n_st),r_rr)
                am=a.sum()/N_rr; a_ep=a.reshape(ep,N_rr)
                rr_v=np.sum(np.sum(a_ep**2,1)-np.sum(a_ep,1)**2/N_rr)
                iid_v=(1-1/N_rr)*np.sum(a*a)
                if si==0:
                    exact.append(np.sqrt(max(rr_v,0)/iid_v))
                    iid_b.append((np.sqrt(1-1/N_rr)+np.sqrt(np.log(20)))*np.sqrt(np.sum(a*a)))
                    rr_b.append((1+np.sqrt(2*np.log(20)))*np.sqrt(max(rr_v,0)))
                iv=[]; rv=[]
                for k in range(50):
                    iv.append(np.linalg.norm(np.bincount(iid_ids[k],weights=a,minlength=N_rr)-am))
                    xrr=np.zeros(N_rr)
                    for e in range(ep): xrr[rr_ids[k,e]]+=a_ep[e]
                    rv.append(np.linalg.norm(xrr-am))
                row.append(np.sqrt(np.mean(np.square(rv))/np.mean(np.square(iv))))
                im.append(np.mean(iv)); rm.append(np.mean(rv))
            ratios.append(row); iid_means.append(im); rr_means.append(rm)
        col=COLORS[j]
        mean_curve(axs[1],m_rr,ratios,positive=True,color=col,label=f"r={r_rr:g}")
        axs[1].plot(m_rr,exact,"--",color=col,lw=1)
        report(f"E.12/E.13 r={r_rr:g}",iid_max_mean_ratio=np.max(np.mean(iid_means,0)/iid_b),
               rr_max_mean_ratio=np.max(np.mean(rr_means,0)/rr_b))
    axs[1].plot([],[],"k--",label="Exact RMS ratio")
    axs[1].axhline(1,color=".55",ls=":",label="Equal RMS")
    axs[1].set(xscale="log",yscale="log",xlabel="EMA memory (steps)",
               ylabel="RMS exposure (RR / IID)",title="(b) Sampling and propagation")
    N_f,alpha,lam,T_f=2000,.05,1.,256; mem=np.geomspace(1.2,500,35)
    for j,B0 in enumerate([16,64,256,512]):
        st=[]
        for h in mem:
            q2=np.sum(qweights(1-1/h,T_f)[1:]**2)
            st.append(np.sqrt(1/N_f**2+min(alpha*lam,q2)/(N_f*B0)))
        axs[2].loglog(mem,st,color=COLORS[j],label=f"B={B0}")
    axs[2].set(xlabel="EMA memory",ylabel="Stability factor",title="(c) D.87 stability factor")
    for ax in axs.flat: ax.legend(fontsize=7.5)
    finish(fig,"06_dataset_exposure")


def dataset_sharpness():
    fig_d6_d7_sharpness_and_rr()


def ridge_trials(N,b0,alpha,T,bvals,S=384,seed=600):
    d=4; lam=.5; rng=np.random.default_rng(seed+N+b0+int(alpha*1000)); truth=np.array([.6,-.4,.3,-.2]); X=rng.normal(size=(S,N,d)); X/=np.linalg.norm(X,axis=2,keepdims=True); y=X@truth+rng.uniform(-.5,.5,(S,N)); w=np.zeros((S,d)); W=[w.copy()]; row=np.arange(S)[:,None]
    assert alpha<=lam/(1+lam)**2
    for t in range(T):
        ids=rng.integers(N,size=(S,b0)); xb=X[row,ids]; yb=y[row,ids]; g=np.mean(xb*(np.einsum('sbd,sd->sb',xb,w)-yb)[:,:,None],axis=1)+lam*w; w=w-alpha*g; w/=np.maximum(1,np.linalg.norm(w,axis=1,keepdims=True)); W.append(w.copy())
    W=np.stack(W,axis=1); xx=np.einsum('snd,sne->sde',X,X)/N; xy=np.einsum('snd,sn->sd',X,y)/N; yy=np.mean(y*y,axis=1)
    def gap(M):
        pop=.5/d*np.sum((M-truth)**2,axis=-1)+.5/12
        emp=.5*(np.einsum('std,sde,ste->st',M,xx,M)-2*np.einsum('std,sd->st',M,xy)+yy[:,None])
        return pop-emp
    online=gap(W); Q=np.stack([qweights(b,T) for b in bvals]); ema=gap(np.einsum('ht,std->shd',Q,W)); defect=ema-online@Q.T
    return defect,online[:,-1],ema

def d8_bounds(N,b0,alpha,T,b):
    lam,L,G,D=.5,1.5,3.,2.; r=np.sqrt(1-2*alpha*lam+(alpha*L)**2); q,ret,K,_,_=finite_kernel(np.full(T,b)); tr=np.trace(K)
    cbar=min(D*D/4*(1-q@q),.5*alpha**2*(G*np.sqrt(K.sum())+G*np.sqrt(tr/b0))**2)
    r1=q@(r**np.arange(T+1)); r2=q@(r**(2*np.arange(T+1)))
    b2=2*L*alpha*G*np.sqrt(2*cbar)*np.sqrt((1-2*r1+r2)/(N*N*(1-r)**2)+(1-1/N)*(1-r2)/(b0*N*(1-r*r)))
    b1=2*L*alpha*G/(N*(1-r))*min(D,2*alpha*G*tr)
    return b2,b1

def fig_gap_transfer():
    betas=np.array([.9,.95,.99]); N,B,a,T=40,8,.18,100
    cases=[("Dataset size",[20,40,80,160,320],lambda x:(x,B,a,T)),
           ("Batch size",[2,4,8,16,32],lambda x:(N,x,a,T)),
           ("Learning rate",[.03,.06,.1,.15,.18,.2],lambda x:(N,B,x,T)),
           ("Horizon",[20,40,80,100,160,320],lambda x:(N,B,a,x))]
    cache={}; fig,axs=plt.subplots(2,2,figsize=(10.8,7.6),layout="constrained")
    for k,(label,xs,fn) in enumerate(cases):
        obs=[]; bd=[]
        for x in xs:
            args=fn(x)
            if args not in cache:
                means=[]
                for seed in SEEDS:
                    dd,_,_=ridge_trials(*args,betas,S=384,seed=600+100000*seed)
                    means.append(dd.mean(0))
                cache[args]=(np.asarray(means),np.array([d8_bounds(*args,b) for b in betas]))
            m,bounds=cache[args]; obs.append(m); bd.append(bounds.min(1))
        obs=np.array(obs); bd=np.array(bd); ax=axs.flat[k]
        for j,b in enumerate(betas):
            mean_band(ax,xs,(obs[:,:,j]/bd[:,None,j]).T,color=COLORS[j],label=rf"$\beta={b:g}$")
        ax.axhline(1,color=THEORY,ls="--",label="Expectation bound")
        ax.axhline(-1,color=THEORY,ls="--"); ax.axhline(0,color=".6",lw=.8)
        ax.set(xscale="log",xlabel=label,ylabel="Signed mean defect / tighter bound",title=f"({chr(97+k)}) {label}")
        ax.set_yscale("symlog",linthresh=1e-5); ax.legend(fontsize=7.5)
    report("D.8 transfer",unique_configs=len(cache),seeds=N_SEEDS,datasets_per_seed=384,
           max_mean_ratio=max(np.max(np.abs(m.mean(0))/b.min(1)) for m,b in cache.values()))
    finish(fig,"07_gap_transfer")
    return cache


def gap_transfer():
    TRANSFER_CACHE=fig_gap_transfer()


def one_epoch_demo():
    # Bounded scalar mean-estimation quadratic, projected SGD with replacement.
    # Exact replace-one response for all N coordinates simultaneously.
    Ns=[64,128,256,512,1024]; B=8; lr=.2; S=12
    rho=np.array([.125,.25,.5,1,2,4,8])
    results={N:[] for N in Ns}
    for seed in SEEDS:
        per_seed={}
        for N in Ns:
            T=int(np.ceil(12*N/B)); rng=seed_rng(820,seed,N)
            y=rng.choice([-1.,1.],size=(S,N)); w=np.zeros(S)
            d=np.zeros((S,N)); m=np.zeros((len(rho),S)); dm=np.zeros((len(rho),S,N))
            tail=np.zeros(S); dtail=np.zeros((S,N)); count=0
            beta=1-1/np.maximum(1,rho*N/B)
            for t in range(T):
                ids=rng.integers(N,size=(S,B))
                w=(1-lr)*w+lr*y[np.arange(S)[:,None],ids].mean(1)
                d*=1-lr
                np.add.at(d,(np.arange(S)[:,None],ids),2*lr/B)
                m=beta[:,None]*m+(1-beta[:,None])*w
                dm=beta[:,None,None]*dm+(1-beta[:,None,None])*d
                if t>=T//2:
                    tail+=w; dtail+=d; count+=1
            per_seed[N]=(m*m/2,dm.max(2),w*w/2,d.max(1),(tail/count)**2/2,(dtail/count).max(1))

        for N in Ns: results[N].append(per_seed[N])
    fig,ax=plt.subplots(2,2,figsize=(10.8,7.7),layout="constrained"); ax=ax.ravel()
    for j,(N,runs) in enumerate(results.items()):
        risk_rat=[]; inf_rat=[]
        for risk,inf,on,oi,tail,ti in runs:
            risk_rat.append(risk.mean(1)/on.mean()); inf_rat.append(inf.mean(1)/oi.mean())
        mean_curve(ax[0],rho,risk_rat,limits=(0,np.inf),color=COLORS[j],label=f"N={N}")
        mean_curve(ax[1],rho,inf_rat,limits=(0,np.inf),color=COLORS[j],label=f"N={N}")
    for a0,title,y in [(ax[0],"(a) Population excess risk","Risk / online risk"),
                       (ax[1],"(b) Replace-one sensitivity","Max change / online max change")]:
        a0.axhline(1,color=THEORY,ls="--",label="Online baseline")
        a0.axvline(1,color=".55",ls=":",label="One epoch")
        a0.set(xscale="log",xlabel="EMA memory / epoch",ylabel=y,title=title)
    for j,(key,label) in enumerate([(2,"Online"),(4,"Tail average")]):
        risk=np.array([[results[N][si][key].mean() for N in Ns] for si in range(N_SEEDS)])
        inf=np.array([[results[N][si][key+1].mean() for N in Ns] for si in range(N_SEEDS)])
        mean_band(ax[2],Ns,risk,positive=True,color=COLORS[j],label=label)
        mean_band(ax[3],Ns,inf,positive=True,color=COLORS[j],label=label)
    for j,k in enumerate([1,3,5]):
        risk=np.array([[results[N][si][0][k].mean() for N in Ns] for si in range(N_SEEDS)])
        inf=np.array([[results[N][si][1][k].mean() for N in Ns] for si in range(N_SEEDS)])
        mean_band(ax[2],Ns,risk,positive=True,color=COLORS[j+2],label=f"EMA rho={rho[k]:g}")
        mean_band(ax[3],Ns,inf,positive=True,color=COLORS[j+2],label=f"EMA rho={rho[k]:g}")
    ax[2].set(xscale="log",yscale="log",xlabel="Dataset size",ylabel="Population excess risk",title="(c) Risk scaling")
    ax[3].set(xscale="log",yscale="log",xlabel="Dataset size",ylabel="Maximum replace-one change",title="(d) Sensitivity scaling")
    for a0 in ax: a0.legend(ncol=2,fontsize=7.5)
    # Tail average is a comparator in the numerical report, not another duplicate plot.
    report("One-epoch memory",dataset_sizes=Ns,
           tail_risk_ratios=[float(np.mean([r[4].mean()/r[2].mean() for r in results[n]])) for n in Ns],
           tail_influence_ratios=[float(np.mean([r[5].mean()/r[3].mean() for r in results[n]])) for n in Ns])
    finish(fig,"one_epoch_memory")


def one_epoch_memory():
    one_epoch_demo()
