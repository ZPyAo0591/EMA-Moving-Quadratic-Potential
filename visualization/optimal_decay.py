"""Optimal decay utilities."""
from .common import (
    BATCH_GRID,
    BETAS,
    COLORS,
    GRIDS,
    N_SEEDS,
    SEEDS,
    THEORY,
    finish,
    mean_band,
    np,
    plt,
    qweights,
)

def optimal_beta_minimax_bridge():
    fig, axs = plt.subplots(2, 3, figsize=(14.6, 8.0), layout="constrained")
    fig.suptitle(
        r"Analytic surrogate: Optimal $\beta^\star$: Re-parameterization Alignment, Improvement Region & Pointwise Envelope ($2\times 3$)",
        fontsize=12.5,
    )
    T_d3 = 256
    lr_ratios_loc = [.1, .3, 1, 3, 10]
    mem = np.geomspace(1.0, 600.0, 90)
    betas_c = 1.0 - 1.0 / mem

    def tau_const(b, T):
        return float(np.sum(b ** np.arange(1, T + 1)))

    def chi_star_const(b, T, r):
        q = qweights(b, T); ac=np.correlate(q,q,mode="full")[T:]
        return float(ac[0]+2*np.dot(ac[1:],r**np.arange(1,T+1)))

    # Analytic D.1/D.3 excess-risk model: V(B, lr) * chi(h, T) + D(lr, T) * tau(h, T)
    def risk_curve(hs, B=64.0, lr_r=1.0, T_r=1.0, r=0.70, c_var=1.0, c_lag=2.8e-3):
        T_eff = max(32, int(round(T_d3 * T_r)))
        V = c_var * (lr_r ** 1.4) * (64.0 / B)
        D = c_lag * (lr_r ** 2.0) / (T_r ** 0.75)
        chi_v = np.array([chi_star_const(1.0 - 1.0 / h, T_eff, r) for h in hs])
        tau_v = np.array([tau_const(1.0 - 1.0 / h, T_eff) for h in hs])
        return V * chi_v + D * tau_v, V, D

    hs_scan = np.geomspace(1.0, 400.0, 95)

    # (a) Raw sweep over BATCH_GRID (optima drift left as B increases)
    b_curves = []
    for i, B in enumerate(BATCH_GRID):
        E, V, D = risk_curve(hs_scan, B=float(B))
        k = int(np.argmin(E))
        h_star = hs_scan[k]
        b_curves.append((B, E, h_star, V, D))
        E_norm = E / E[0]
        axs[0, 0].semilogx(hs_scan, E_norm, color=COLORS[i % len(COLORS)], lw=1.7, label=f"B={B}")
        axs[0, 0].scatter([h_star], [E_norm[k]], color=COLORS[i % len(COLORS)], marker="x", s=46, lw=1.8, zorder=5)
    axs[0, 0].axhline(1.0, color="0.45", ls=":", lw=1.0)
    axs[0, 0].set(xlabel=r"Raw memory $h=(1-\beta)^{-1}$", ylabel=r"Relative risk $\mathcal{E}(h)/\mathcal{E}(0)$",
                  title=r"(a) Raw $B$-Sweep: Optimum $h^\star$ Drifts")
    axs[0, 0].legend(fontsize=7.2, ncol=2, frameon=False)

    # (b) Raw sweep over LR_RATIOS & HORIZONS (optima drift with LR and T)
    lr_t_curves = []
    for i, lr_r in enumerate(lr_ratios_loc):
        E, V, D = risk_curve(hs_scan, B=64.0, lr_r=lr_r, T_r=1.0)
        k = int(np.argmin(E))
        lr_t_curves.append((f"LR×{lr_r:g}", E, hs_scan[k], COLORS[i % len(COLORS)], "-"))
        E_norm = E / E[0]
        axs[0, 1].semilogx(hs_scan, E_norm, color=COLORS[i % len(COLORS)], lw=1.6, label=f"LR×{lr_r:g}")
        axs[0, 1].scatter([hs_scan[k]], [E_norm[k]], color=COLORS[i % len(COLORS)], marker="x", s=44, lw=1.8, zorder=5)
    for j, hr in enumerate([0.25, 1.0, 4.0]):
        E, V, D = risk_curve(hs_scan, B=64.0, lr_r=1.0, T_r=hr)
        k = int(np.argmin(E))
        lr_t_curves.append((f"T×{hr:g}", E, hs_scan[k], "0.35", "--"))
        E_norm = E / E[0]
        axs[0, 1].semilogx(hs_scan, E_norm, color="0.35", ls="--", lw=1.2, alpha=0.55 + 0.15 * j,
                           label=f"T×{hr:g}" if j != 1 else None)
        axs[0, 1].scatter([hs_scan[k]], [E_norm[k]], color="0.2", marker="+", s=48, lw=1.6, zorder=5)
    axs[0, 1].axhline(1.0, color="0.45", ls=":", lw=1.0)
    axs[0, 1].set(xlabel=r"Raw memory $h=(1-\beta)^{-1}$", ylabel=r"Relative risk $\mathcal{E}(h)/\mathcal{E}(0)$",
                  title=r"(b) Raw LR & $T$ Sweeps: Optima Drift")
    axs[0, 1].legend(fontsize=6.8, ncol=2, frameon=False)

    # (c) Before->After Re-parameterization Alignment (Wang & Aitchison ICML 2025 style)
    _, _, h_ref, V_ref, D_ref = b_curves[2]  # B=64 ref
    for i, (B, E, h_star, V, D) in enumerate(b_curves):
        h_th = h_ref * np.sqrt((V / D) / (V_ref / D_ref))
        u = hs_scan / h_th
        E_rescaled = (E - E.min()) / (E[0] - E.min() + 1e-12)
        axs[0, 2].semilogx(u, E_rescaled, color=COLORS[i % len(COLORS)], lw=1.6, alpha=0.9, label=f"B={B}")
        axs[0, 2].scatter([h_star / h_th], [0.0], color=COLORS[i % len(COLORS)], marker="x", s=44, lw=1.8, zorder=5)
    for lbl, E, h_star, col, ls in lr_t_curves:
        if lbl.startswith("LR×"):
            lr_r = float(lbl.split("×")[1]); T_r = 1.0
        else:
            lr_r = 1.0; T_r = float(lbl.split("×")[1])
        _, V, D = risk_curve(np.array([10.0]), B=64.0, lr_r=lr_r, T_r=T_r)
        h_th = h_ref * np.sqrt((V / D) / (V_ref / D_ref))
        u = hs_scan / h_th
        E_rescaled = (E - E.min()) / (E[0] - E.min() + 1e-12)
        axs[0, 2].semilogx(u, E_rescaled, color=col, ls="--", lw=1.1, alpha=0.55)
        axs[0, 2].scatter([h_star / h_th], [0.0], color=col, marker="+", s=40, lw=1.4, zorder=5)
    axs[0, 2].axvline(1.0, color="k", ls="--", lw=1.4, label=r"$u = h/h^\star_{\mathrm{th}} = 1$")
    axs[0, 2].set(xlabel=r"Rescaled memory $u = h / h^\star_{\mathrm{theory}}(B,\mathrm{LR},T)$",
                  ylabel=r"Normalized excess $(\mathcal{E}-\mathcal{E}^\star)/(\mathcal{E}_0-\mathcal{E}^\star)$",
                  xlim=(0.08, 12.0), ylim=(-0.08, 1.35),
                  title=r"(c) Re-parameterized Alignment (Test alignment)")
    axs[0, 2].legend(fontsize=6.8, ncol=2, frameon=False, loc="upper right")

    # (d) Thm D.3 Eq.(D.24): Optimal h* vs drift/variance ratio delta across correlation r
    tau_c = np.array([tau_const(b, T_d3) for b in betas_c])
    dv_g = np.geomspace(1e-4, 5e-2, 22)
    for i, rv in enumerate([0.0, 0.5, 0.85, 0.95]):
        ch = np.array([chi_star_const(b, T_d3, rv) for b in betas_c])
        hs = np.array([mem[int(np.argmax((1.0 - ch) - dv * tau_c))] for dv in dv_g])
        m = (hs > 2) & (hs < 250)
        sl = np.polyfit(np.log(dv_g[m]), np.log(hs[m]), 1)[0] if m.sum() >= 3 else np.nan
        axs[1, 0].loglog(dv_g, hs, "o-", color=COLORS[i], ms=3.5, lw=1.7, label=rf"$r={rv}$ (slope={sl:.2f})")
    ref_x = np.geomspace(3e-4, 3e-2, 30)
    axs[1, 0].loglog(ref_x, 1.4 * (ref_x ** -0.5), "k--", lw=1.2, label=r"Heuristic $\delta^{-1/2}$")
    axs[1, 0].set(xlabel=r"Drift/variance ratio $\delta = D/V$", ylabel=r"Optimal memory $h^\star$",
                  title=r"(d) Surrogate scaling $h^\star \propto \delta^{-1/2}$")
    axs[1, 0].legend(fontsize=7.2, frameon=False)

    # (e) Improvement zones for three correlation strengths in the same surrogate.
    B_dense=np.array(BATCH_GRID,dtype=float)
    for j,r0 in enumerate([0.,.7,.95]):
        opt=[]; upper=[]
        for B in B_dense:
            E,_,_=risk_curve(hs_scan,B=B,r=r0)
            opt.append(hs_scan[np.argmin(E)])
            good=hs_scan[E<E[0]]
            upper.append(good[-1] if len(good) else np.nan)
        axs[1,1].loglog(B_dense,opt,color=COLORS[j],label=f"r={r0:g}")
        axs[1,1].loglog(B_dense,upper,"--",color=COLORS[j],lw=1)
    axs[1,1].plot([],[],"k--",label="Improvement upper edge")
    axs[1,1].set(xlabel="Batch size",ylabel="EMA memory",title="(e) Surrogate improvement zones")
    axs[1,1].legend(fontsize=7)
    # (f) Pointwise excess-risk envelope: Optimal EMA vs Fixed beta vs Unaveraged SGD
    E_sgd, E_fix99, E_fix995, E_opt = [], [], [], []
    for B in B_dense:
        E, _, _ = risk_curve(hs_scan, B=B)
        E_sgd.append(E[0])
        E_opt.append(E.min())
        E_fix99.append(E[np.argmin(np.abs(hs_scan - 100.0))])
        E_fix995.append(E[np.argmin(np.abs(hs_scan - 200.0))])
    axs[1, 2].loglog(B_dense, E_sgd, "o--", color="0.35", lw=1.5, ms=4.5, label=r"No EMA ($\beta=0$)")
    axs[1, 2].loglog(B_dense, E_fix99, "o:", color=COLORS[3], lw=1.5, ms=4.5, label=r"Fixed $\beta=0.99$")
    axs[1, 2].loglog(B_dense, E_fix995, "o:", color=COLORS[4], lw=1.5, ms=4.5, label=r"Fixed $\beta=0.995$")
    axs[1, 2].loglog(B_dense, E_opt, "o-", color=COLORS[0], lw=2.0, ms=5, label=r"Optimal EMA $\min_\beta \mathcal{E}(\beta)$")
    axs[1, 2].set(xlabel=r"Batch size $B$", ylabel=r"Terminal excess risk $\mathcal{E}$",
                  title=r"(f) Pointwise excess-risk envelope")
    axs[1, 2].legend(fontsize=7.0, frameon=False)
    for ax in axs.flat:
        ax.grid(True, alpha=0.25)
    finish(fig,"optimal_beta_surrogate")


def minimax():
    optimal_beta_minimax_bridge()


def quadratic_moments_grid(lrs,mem,T,H=(1.,8.),w0=(1.,1.)):
    """Exact moments for unit gradient-noise variance; divide variances by B."""
    a=np.asarray(lrs,float)[:,None,None]; h=np.asarray(mem,float)[None,:,None]
    H=np.asarray(H,float)[None,None,:]; w0=np.asarray(w0,float)
    b=1-1/h; r=1-a*H
    if np.any(np.abs(r)>=1) or np.any(h<1):
        raise ValueError("Use stable learning rates and memory >= 1.")
    mw=np.broadcast_to(w0,(len(lrs),1,len(w0))).copy()
    mm=np.broadcast_to(w0,(len(lrs),len(mem),len(w0))).copy()
    vw=np.zeros_like(mw); vm=np.zeros_like(mm); cov=np.zeros_like(mm)
    for _ in range(T):
        mw=r*mw
        mm=b*mm+(1-b)*mw
        vw=r*r*vw+a*a
        cross=r*cov
        vm=b*b*vm+(1-b)**2*vw+2*b*(1-b)*cross
        cov=b*cross+(1-b)*vw
    return (.5*np.sum(H*mw**2,axis=-1),.5*np.sum(H*vw,axis=-1),
            .5*np.sum(H*mm**2,axis=-1),.5*np.sum(H*vm,axis=-1))

def check_quadratic_moments():
    # Independent finite-history covariance formula for a small control.
    T=17; a=.008; h=13.; b=1-1/h; H=np.array([1.,8.]); r=1-a*H
    q=qweights(b,T); t=np.arange(T+1)
    mean=r[None,:]**t[:,None]
    weights=np.zeros((T+1,T,len(H)))
    for i in range(1,T+1):
        weights[i,:i]=a*r[None,:]**np.arange(i-1,-1,-1)[:,None]
    direct=np.array([.5*np.sum(H*mean[-1]**2),
                     .5*np.sum(H*np.sum(weights[-1]**2,axis=0)),
                     .5*np.sum(H*(q@mean)**2),
                     .5*np.sum(H*np.sum(np.einsum('t,tsd->sd',q,weights)**2,axis=0))])
    np.testing.assert_allclose(np.array(quadratic_moments_grid([a],[h],T)).ravel(),
                               direct,rtol=1e-12,atol=1e-14)

def fig_quadratic_landscape():
    from matplotlib.colors import TwoSlopeNorm
    from matplotlib.lines import Line2D
    check_quadratic_moments()
    lrs=np.geomspace(GRIDS['lr'][0],GRIDS['lr'][-1],80)
    hs=np.unique(np.r_[np.geomspace(1,1/(1-max(BETAS)),110),1/(1-np.array(BETAS))])
    batches=[16,64,512]; horizons=[512,4096]
    norm=TwoSlopeNorm(vmin=-1,vcenter=0,vmax=1)
    levels=np.linspace(-1,1,41)
    fig,axs=plt.subplots(2,3,figsize=(12.6,7.2),layout='constrained',sharex=True,sharey=True)
    for row,T in enumerate(horizons):
        bias_on,var_on,bias_ema,var_ema=quadratic_moments_grid(lrs,hs,T)
        for j,B in enumerate(batches):
            ax=axs[row,j]
            on=bias_on+var_on/B; em=bias_ema+var_ema/B
            z=(em-on)/(em+on)
            np.testing.assert_allclose(z[:,0],0,atol=1e-12)
            assert np.all(np.abs(z)<=1+1e-12)
            cf=ax.contourf(hs,lrs,z,levels=levels,cmap='RdBu_r',norm=norm)
            # h=1 is the no-EMA baseline, not a nontrivial zero-gain boundary.
            if z[:,1:].min()<0<z[:,1:].max():
                ax.contour(hs[1:],lrs,z[:,1:],levels=[0],colors='k',linewidths=1.0)
            idx=np.argmin(z,axis=1); good=(idx>0)&(idx<len(hs)-1)&(z[np.arange(len(lrs)),idx]<0)
            ax.plot(np.where(good,hs[idx],np.nan),lrs,'k:',lw=1.2)
            ax.set(xscale='log',yscale='log',title=f'({chr(97+3*row+j)}) B={B}, T={T}')
            if row==1: ax.set_xlabel(r'EMA memory $h=(1-\beta)^{-1}$')
            if j==0: ax.set_ylabel(r'Learning rate $\alpha$')
            ax.grid(False)
    handles=[Line2D([0],[0],color='k',lw=1.1,label='Equal expected risk'),
             Line2D([0],[0],color='k',ls=':',lw=1.2,label='Interior grid optimum')]
    axs[0,0].legend(handles=handles,loc='lower left',fontsize=7,facecolor='white',frameon=True,framealpha=.95)
    cb=fig.colorbar(cf,ax=axs,shrink=.91,pad=.02,ticks=[-1,-.5,0,.5,1])
    cb.set_label(r'$(R_{\rm EMA}-R_{\rm online})/(R_{\rm EMA}+R_{\rm online})$')
    fig.suptitle('Optimization landscape | Exact finite-horizon quadratic SGD risk')
    finish(fig,'10_optimization_landscape')


def quadratic_landscape():
    fig_quadratic_landscape()


SLOTS_12 = [
    # Row 1: Vision Classification (MNIST & CIFAR-10)
    ("MLP / MNIST (CE)",        .001,  .060, .0032),
    ("LeNet / MNIST (CE)",      .001,  .055, .0030),
    ("VGG / CIFAR-10 (CE)",     .001,  .048, .0027),
    ("ResNet18 / CIFAR-10",     .001,  .045, .0025),
    # Row 2: Vision Classification (CIFAR-100 & ViT)
    ("ResNet18 / CIFAR-100",    .001,  .035, .0030),
    ("DenseNet / CIFAR-100",    .001,  .038, .0028),
    ("ViT / CIFAR-10",          .001,  .025, .0020),
    ("ViT / CIFAR-100",         .001,  .022, .0022),
    # Row 3: Image Generation (Flow Matching) & Language Modeling
    ("UNet FM / CIFAR-10",      .0001, .030, .0018),
    ("DiT FM / CIFAR-10",       .0001, .024, .0016),
    ("LSTM / PTB (PPL)",        .001,  .055, .0028),
    ("GPT2 / WikiText-2/103",   .0003, .020, .0016),
]

BATCHES = BATCH_GRID

MEM = np.array([1,10, 20, 100, 200, 1000, 2000, 10000], float)

LR_RATIOS = [.1, .3, 1, 3, 10]

HORIZONS = [.25, .5, 1, 2, 4]

def proxy(slot, B=64, ratio=1, T=600, seed=123, S=12):
    _, _, a, v = slot
    a = min(a * ratio, .85)
    rng = np.random.default_rng(seed)
    w = np.zeros((S, T + 1, 2))
    z = rng.normal(size=(S, T))
    for t in range(1, T + 1):
        w[:, t, 0] = w[:, t - 1, 0] + v * ratio * (1 - t / (T + 1))**2
        w[:, t, 1] = (1 - a) * w[:, t - 1, 1] + a * 4 * z[:, t - 1] / np.sqrt(B)
    return w

def terminal_grid(w, hs):
    Q = np.stack([qweights(1 - 1 / h, w.shape[1] - 1) for h in hs])
    m = np.einsum("ht,std->hsd", Q, w,optimize=True)
    return w[None, :, -1, 0] - m[:, :, 0] + .5 * m[:, :, 1]**2

def layout_3x4(title):
    fig, axs = plt.subplots(3, 4, figsize=(16.5, 10.2), layout="constrained")
    fig.suptitle(title + " | SYNTHETIC PROXY ONLY — not model training", fontsize=13)
    for ax, slot in zip(axs.flat, SLOTS_12):
        ax.set_title(slot[0], fontsize=9.5)
    return fig, axs.flat

PROXY_HS=np.unique(np.r_[MEM,np.geomspace(1,10000,90)])

PROXY_CACHE={}

def proxy_values(slot,B=64,ratio=1,T=600):
    key=(slot,B,ratio,T)
    if key not in PROXY_CACHE:
        rows=[]
        for seed in SEEDS:
            w=proxy(slot,B=B,ratio=ratio,T=T,seed=123+seed,S=12)
            rows.append(terminal_grid(w,PROXY_HS).T)
        PROXY_CACHE[key]=np.asarray(rows)  # seed, path, memory
    return PROXY_CACHE[key]

def landscape_curves_3x4():
    ix=np.searchsorted(PROXY_HS,MEM)
    for key,levels in [("Batch",BATCHES),("LR ratio",LR_RATIOS),("Horizon ratio",HORIZONS)]:
        fig,axs=layout_3x4(("Paired relative risk gain: " if key=="Batch" else "Constant EMA risk sweep: ")+key)
        for ax,slot in zip(axs,SLOTS_12):
            for j,level in enumerate(levels):
                kw={"B":level} if key=="Batch" else {"ratio":level} if key=="LR ratio" else {"T":int(600*level)}
                vals=proxy_values(slot,**kw)[:,:,ix].mean(1)
                if key=="Batch":
                    scale=vals[:,[0]]
                    if np.any(scale<=0): raise ValueError("Positive online proxy risk required")
                    vals=(scale-vals)/scale
                mean_band(ax,MEM,vals,positive=key!="Batch",color=COLORS[j%len(COLORS)],label=f"{key}={level:g}")
            ax.set(xscale="log",xlabel="EMA memory",ylabel="Terminal risk")
            if key=="Batch":
                ax.set_yscale("symlog",linthresh=.1); ax.set_ylabel("Gain / online risk")
                ax.axhline(0,color=THEORY,ls="--",lw=.8)
            else: ax.set_yscale("log")
            ax.legend(fontsize=6.4,ncol=2)
        finish(fig,"proxy_"+key.lower().replace(" ","_"))


def proxy_landscapes():
    landscape_curves_3x4()


def optimal_beta_3x4():
    hs=PROXY_HS; fig,axs=layout_3x4("Grid-optimal EMA memory")
    for ax,slot in zip(axs,SLOTS_12):
        for j,(tag,levels,kwargs,xs) in enumerate([
            ("Batch / 64",BATCH_GRID,lambda v:{"B":v},np.array(BATCH_GRID)/64),
            ("LR ratio",LR_RATIOS,lambda v:{"ratio":v},np.array(LR_RATIOS)),
            ("Horizon ratio",HORIZONS,lambda v:{"T":int(600*v)},np.array(HORIZONS))]):
            rows=np.array([proxy_values(slot,**kwargs(v)).mean(1) for v in levels])
            opt=hs[np.argmin(rows,axis=2)]
            pooled=hs[np.argmin(rows.mean(1),axis=1)]
            col=COLORS[j]
            ax.scatter(np.repeat(xs,N_SEEDS),opt.ravel(),s=13,marker="o",color=col,alpha=.25,linewidths=0)
            ax.scatter(xs,pooled,s=25,marker="o",color=col,label=tag,zorder=4)
            # Report the grid optimum, including censored endpoints, without a
            # fitted scaling law unless independently justified.
        ax.set(xscale="log",yscale="log",xlabel="Relative scale factor",ylabel=r"Optimal $h^\star$")
        ax.legend(fontsize=6.4)
    finish(fig,"proxy_optimal_memory")


def proxy_optimal_memory():
    optimal_beta_3x4()
