"""Common utilities."""


import numpy as np
import matplotlib.pyplot as plt
from cycler import cycler
plt.rcParams.update({
 "font.family":"DejaVu Sans", "mathtext.fontset":"stix",
 "font.size":10, "axes.labelsize":10, "axes.titlesize":11,
 "axes.spines.top":False,"axes.spines.right":False,
 "axes.grid":True,"grid.alpha":.16,"grid.linewidth":.55,
 "axes.axisbelow":True,"legend.frameon":False,"legend.fontsize":8,
 "figure.dpi":125,"savefig.dpi":300,"pdf.fonttype":42,
 "axes.prop_cycle":cycler(color=["#0072B2","#D55E00","#009E73","#CC79A7","#E69F00","#56B4E9"]),
 "lines.linewidth":1.8})
SEEDS=(0,1,2,3,4)
N_SEEDS=len(SEEDS)
BAND_ALPHA=.16
MIN_REAL_SEEDS=5
SEED_RESULTS={}
def seed_rng(experiment,seed,*keys):
    return np.random.default_rng(np.random.SeedSequence([experiment,seed,*keys]))

def mean_curve(ax,x,values,*,positive=None,limits=None,**kwargs):
    """One value per independent seed and x; arithmetic mean +/- sample SD.
    On log axes only the displayed lower edge is clipped to a positive value.
    The unmodified seed values, mean and SD are retained in SEED_RESULTS.
    """
    x=np.asarray(x,float); values=np.asarray(values,float)
    if values.ndim!=2 or values.shape[1]!=len(x) or values.shape[0]<2:
        raise ValueError("Expected [independent seed, x] with >=2 seeds.")
    if not np.isfinite(values).all():
        raise ValueError("Nonfinite seed values.")
    mu=values.mean(0); sd=values.std(0,ddof=1)
    low=mu-sd; high=mu+sd
    if positive is None: positive=ax.get_yscale()=="log"
    if positive:
        if np.any(mu<=0): raise ValueError("Log-scale means must be positive.")
        low=np.maximum(low,mu*1e-3)
    if limits is not None:
        low=np.maximum(low,limits[0]); high=np.minimum(high,limits[1])
    line,=ax.plot(x,mu,**kwargs)
    band=ax.fill_between(x,low,high,color=line.get_color(),alpha=BAND_ALPHA,
                         linewidth=0,label="_nolegend_",zorder=line.get_zorder()-.2)
    band.set_gid("seed_sd_band")
    line.set_gid("seed_mean")
    SEED_RESULTS.setdefault(ax,[]).append(dict(label=line.get_label(),x=x.copy(),
                         values=values.copy(),mean=mu,sd=sd))
    return line


def mean_band(ax,x,values,**kwargs):
    return mean_curve(ax,x,values,**kwargs)


BATCH_GRID=[16,32,64,128,256,512]

from itertools import product
COLORS=["#0072B2","#D55E00","#009E73","#CC79A7","#E69F00","#56B4E9","#444444"]
BETAS=[.9,.95,.99,.995,.999,.9995,.9999]
BASE=dict(lr=.001,batch=64,beta=.99,T=128,N=50000,r=.7,momentum=.9)
GRIDS=dict(lr=np.geomspace(.0001,.01,9),batch=np.array([16,32,64,128,256,512]),beta=np.array([.9,.95,.97,.99,.995,.999,.9995,.9999]),T=np.array([8,16,32,64,128,256,512]),N=np.array([2000,5000,10000,25000,50000]),r=np.array([0,.2,.4,.6,.8,.9,.95,.99]),momentum=np.array([0,.3,.5,.7,.9,.95,.99]))
LEVELS=dict(lr=[.0001,.0003,.001,.003,.01],batch=[16,32,64,128,256,512],beta=BETAS,T=[16,32,64,128,256,512],N=[2000,5000,10000,25000,50000],r=[0,.3,.6,.85,.95],momentum=[0,.5,.9,.95,.99])
LABELS=dict(lr="Learning rate",batch="Batch size",beta="EMA memory (steps)",T="Optimizer steps",N="Dataset size",r="Correlation / propagation",momentum="Momentum")
def qweights(b,T): return np.r_[b**T,(1-b)*b**np.arange(T-1,-1,-1)]
def noise_exact(p):
    b,T,a,B=p['beta'],int(p['T']),p['lr'],p['batch']
    return a*a/B*b*b*(-np.expm1(2*T*np.log(b)))/(1-b*b)
def paths(p,seed,kind="updates"):
    rng=np.random.default_rng(seed); T=int(p['T']); a=p['lr']; B=p['batch']; r=p['r']
    z=rng.normal(size=(T,8))/np.sqrt(8)
    if kind=="paired":
        d=np.zeros((T+1,8))
        for i in range(T): d[i+1]=r*d[i]+a*z[i]/np.sqrt(B)/p['N']
        return d
    if kind=="ar":
        w=np.empty((T+1,8)); w[0]=rng.normal(size=8)/np.sqrt(8)
        for i in range(T): w[i+1]=r*w[i]+np.sqrt(1-r*r)*z[i]
        return w
    return np.vstack([np.zeros(8),np.cumsum(a*(z/np.sqrt(B)+.02),axis=0)])
def stats(p,seed,kind="updates"):
    w=paths(p,seed,kind); b=p['beta']; T=int(p['T']); q=qweights(b,T)
    m=q@w; d=np.diff(w,axis=0); lag=np.linalg.norm(m-w[-1]); c=.5*np.sum(q*np.sum((w-m)**2,axis=1))
    bound=np.dot(b**np.arange(T,0,-1),np.linalg.norm(d,axis=1))
    return w,q,m,lag,c,bound
def evaluate(metric,p,seed):
    b,T,a,B,N,r=p['beta'],int(p['T']),p['lr'],p['batch'],p['N'],p['r']
    if metric=="noise":
        rng=np.random.default_rng(seed); z=rng.normal(size=(T,8))/np.sqrt(8)
        return np.linalg.norm((a/np.sqrt(B)*b**np.arange(T,0,-1))@z)**2
    if metric=="sensitivity": return 1-p['momentum']
    if metric=="contraction": return b*b
    if metric=="spectral_lower": return 1/(1+np.sqrt(b))**2
    if metric=="spectral_upper": return 1/(1-np.sqrt(b))**2
    if metric=="exposure": return np.sum(qweights(b,T)*r**np.arange(T+1))
    kind="paired" if metric in ("paired","cancel","propagation","transfer") else "ar" if metric=="ar" else "updates"
    w,q,m,lag,c,bound=stats(p,seed,kind)
    if metric=="lag": return lag
    if metric=="lag_bound": return bound
    if metric=="tight": return lag/max(bound,1e-30)
    if metric=="potential": return c
    if metric=="direction":
        d=np.diff(w[:,0]); E=(1-b)*np.dot(b**np.arange(T,0,-1),d*d)
        return np.dot(q,(w[:,0]-m[0])**2)/max(E,1e-30)
    if metric=="representation":
        # Scalar quadratic prediction, Hessian operator norm 2; equality in C.42.
        return abs(q@np.sum(w*w,axis=1)-np.dot(m,m))
    if metric in ("progress","diversity","residual","gain","risk"):
        # Affine prediction and half squared loss on fixed synthetic target.
        losses=.5*np.sum((w-.1)**2,axis=1); ema=.5*np.sum((m-.1)**2)
        P=q@losses-losses[-1]; D=q@losses-ema
        return dict(progress=P,diversity=D,residual=0.,gain=losses[-1]-ema,risk=ema)[metric]
    if metric=="ar": return np.sum(q*np.sum(w*w,axis=1))-np.dot(m,m)
    if metric=="paired": return np.linalg.norm(m)
    if metric=="cancel": return 1-np.dot(m,m)/max(np.dot(q,np.sum(w*w,axis=1)),1e-30)
    if metric=="propagation":
        # deterministic envelope for the realized innovation norms
        z=np.linalg.norm(w[1:]-r*w[:-1],axis=1); u=np.r_[0.,np.zeros(T)]
        for i in range(T): u[i+1]=r*u[i]+z[i]
        return q@u
    if metric=="transfer": return abs(np.dot(m,m)-q@np.sum(w*w,axis=1))
    if metric=="dataset":
        # Additive independent-coordinate toy: w_t = g_t * sample mean; D.73 upper equality.
        g=1-np.exp(-np.arange(T+1)/32); return (q@(g*g)-(q@g)**2)/N
    raise ValueError(metric)
def reference(metric,p):
    if metric=="noise": return noise_exact(p)
    if metric=="representation": return None
    if metric=="ar":
        q=qweights(p['beta'],int(p['T'])); i=np.arange(len(q))
        return 1-(np.dot(q,q)+2*sum(p['r']**k*np.dot(q[:-k],q[k:]) for k in range(1,len(q))))
    return None

DEPENDENCIES={"contraction":{"beta"},"spectral_lower":{"beta"},"spectral_upper":{"beta"},
 "exposure":{"beta","T","r"},"dataset":{"beta","T","N"},"ar":{"beta","T","r"},
 "cancel":{"beta","T","r"},"paired":{"beta","T","r","lr","batch","N"},
 "propagation":{"beta","T","r","lr","batch","N"}}

from functools import lru_cache
@lru_cache(maxsize=None)
def _cached_evaluate(metric,items,seed):
    return evaluate(metric,dict(items),seed)

def sweep_group(title,panels,overrides=None):
    overrides=overrides or {}
    cols=2 if len(panels)==4 else min(3,len(panels))
    rows=(len(panels)+cols-1)//cols
    fig,axs=plt.subplots(rows,cols,figsize=(6.8 if cols==1 else 4.6*cols,3.9*rows+.25),squeeze=False,layout="constrained")
    for ax in axs.flat[len(panels):]: ax.remove()
    for k,(ax,(x,c,m)) in enumerate(zip(axs.flat,panels)):
        if (x,c,m) in overrides:
            overrides[(x,c,m)](ax); ax.set_title(f"({chr(97+k)}) "+ax.get_title()); continue
        g=GRIDS[x]; xx=1/(1-g) if x=="beta" else g; levels=LEVELS[c]
        A=np.array([[[ _cached_evaluate(m,tuple(sorted({**BASE,x:float(v),c:float(l)}.items())),seed)
                        for seed in SEEDS] for v in g] for l in levels])
        if x not in ("r","momentum"): ax.set_xscale("log")
        if m not in ("gain","progress","cancel","tight") and np.all(A>0): ax.set_yscale("log")
        for j,l in enumerate(levels):
            label=f"{c}={l:g}"; col=COLORS[j%len(COLORS)]
            if m in ("exposure","dataset","contraction","spectral_lower","spectral_upper"):
                ax.plot(xx,A[j,:,0],color=col,label=label)
            else:
                mean_band(ax,xx,A[j].T,color=col,label=label)
            ref=[reference(m,{**BASE,x:float(v),c:float(l)}) for v in g]
            if ref[0] is not None: ax.plot(xx,ref,color=col,ls="--",lw=.9)
        if m in ("noise","ar"): ax.plot([],[],"k--",label="Exact reference")
        if m=="tight": ax.axhline(1,color=THEORY,ls="--",lw=1)
        ax.set(xlabel=LABELS[x],ylabel=m.replace("_"," ").title(),title=f"({chr(97+k)}) {LABELS[x]} × {c}")
        ax.legend(fontsize=7,ncol=2)
    fig.suptitle(title+" | Analytical / synthetic controls")
    finish(fig,"sweep_"+title.split()[0].replace(".","_"))


from pathlib import Path
from scipy.stats import t as student_t
from itertools import combinations
import os
EXPORT_FIGURES = False
FIG_DIR = Path('figures_theory')
THEORY = '0.18'

def finite_weights(beta):
    beta=np.asarray(beta,dtype=float)
    assert beta.ndim==1 and np.all((beta>0)&(beta<1))
    B=np.cumprod(beta[::-1])[::-1]
    q=np.r_[B[0],(1-beta)*np.r_[B[1:],1.]]
    np.testing.assert_allclose(q.sum(),1,atol=2e-14)
    return q,B

def finite_kernel(beta):
    q,B=finite_weights(beta); beta=np.asarray(beta)
    i=np.arange(len(beta)); K=B[np.minimum.outer(i,i)]*(1-B[np.maximum.outer(i,i)])
    D=(1-beta)*B
    M=K/np.sqrt(np.outer(D,D))
    return q,B,K,D,M

def history_stats(w,beta):
    q,B=finite_weights(beta); w=np.asarray(w); m=q@w
    centered=w-m; cov=(centered.T*q)@centered
    increments=np.diff(w,axis=0)
    return m,.5*np.trace(cov),np.linalg.norm(m-w[-1]),B@np.linalg.norm(increments,axis=1)

def retained_response(q,r):
    H=np.empty(len(q)-1); H[-1]=q[-1]
    for s in range(len(H)-2,-1,-1): H[s]=q[s+1]+r*H[s+1]
    return H

def ci95(x,axis=0):
    x=np.asarray(x); n=x.shape[axis]; m=x.mean(axis=axis)
    return m,student_t.ppf(.975,n-1)*x.std(axis=axis,ddof=1)/np.sqrt(n)

MAIN_SOURCE_NAMES = {
    "01_geometry_schedules", "02_spectral_sharpness", "04_risk_decomposition",
    "09_expected_correlated", "05_paired_sgd", "06_dataset_exposure",
    "07_gap_transfer", "08_pipeline_metrics", "08_cpu_control_metrics",
}
MAIN_SOURCE_FIGURES = {}

def finish(fig,name):
    MAIN_SOURCE_FIGURES[name] = fig
    if any(ax in SEED_RESULTS for ax in fig.axes):
        fig.supxlabel(r"Shading: mean $\pm$ 1 SD across independent seeds",fontsize=8,color=".35")
    if EXPORT_FIGURES:
        FIG_DIR.mkdir(exist_ok=True,parents=True)
        fig.savefig(FIG_DIR/f'{name}.pdf',bbox_inches='tight')
        fig.savefig(FIG_DIR/f'{name}.png',dpi=300,bbox_inches='tight')
    # In a notebook, display only this figure (not every open Matplotlib figure).
    try:
        from IPython import get_ipython
        from IPython.display import display
    except ImportError:
        get_ipython = None
    if get_ipython is not None and get_ipython() is not None:
        display(fig)
    else:
        plt.show()
    plt.close(fig)

def parity(ax,x,y,label=None,**kwargs):
    x,y=np.asarray(x),np.asarray(y)
    ax.scatter(x,y,label=label,**kwargs)

def diagonal(ax,x,y,log=False,label='Equality'):
    v=np.r_[np.ravel(x),np.ravel(y)]; v=v[np.isfinite(v)]
    if log: v=v[v>0]; lo,hi=v.min()*.8,v.max()*1.25; ax.set(xscale='log',yscale='log')
    else: lo,hi=v.min(),v.max(); pad=max((hi-lo)*.06,1e-12); lo-=pad; hi+=pad
    ax.plot([lo,hi],[lo,hi],'--',color=THEORY,lw=1.2,label=label,zorder=1)
    ax.set(xlim=(lo,hi),ylim=(lo,hi),aspect='equal',adjustable='box')

# Targeted diagnostics for formerly overlapping / low-information panels.
# The original synthetic update model is unchanged: iid centered noise plus drift.
def expected_potential(alpha,B,b,T):
    q=qweights(b,T); t=np.arange(T+1,dtype=float)
    ret=b**np.arange(T,0,-1)
    drift=.5*8*(.02*alpha)**2*(q@(t*t)-(q@t)**2)
    noise=.5*alpha**2/B*np.sum(ret*(1-ret))
    return drift,noise

def panel_noise_share(ax):
    T=GRIDS["T"]
    for j,B in enumerate([16,64,512]):
        for b,ls in [(.95,"-"),(.999,"--")]:
            dn=np.array([expected_potential(BASE["lr"],B,b,int(t)) for t in T])
            ax.plot(T,dn[:,1]/dn.sum(1),marker="o",ms=3,color=COLORS[j],ls=ls,
                    label=f"B={B}, β={b:g}")
    ax.set(xscale="log",ylim=(-.02,1.02),xlabel="Optimizer steps",
           ylabel="Noise share of expected potential",title="Drift–noise separation")
    ax.legend(fontsize=7,ncol=2)


def panel_tightness(ax):
    T=128; mem=1/(1-GRIDS["beta"])
    for j,(label,drift) in enumerate([("Centered",0.),("Mixed",.3),("Drift dominated",2.)]):
        rows=[]
        for seed in SEEDS:
            inc=seed_rng(66,seed).normal(size=(64,T,8))/np.sqrt(8)
            inc[:,:,0]+=drift
            vals=[]
            for b in GRIDS["beta"]:
                ret=b**np.arange(T,0,-1)
                lag=np.linalg.norm(np.einsum("t,std->sd",ret,inc),axis=1)
                upper=np.linalg.norm(inc,axis=2)@ret
                vals.append(np.mean(lag/upper))
            rows.append(vals)
        mean_band(ax,mem,rows,limits=(0,1),color=COLORS[j],label=label)
    ax.axhline(1,color=THEORY,ls="--",label="B.1 upper")
    ax.set(xscale="log",ylim=(0,1.05),xlabel="EMA memory (steps)",
           ylabel="Lag / retained bound",title="Tightness vs update coherence")
    ax.legend(fontsize=8)

def panel_expected_potential(ax):
    T=128; S=256; a=BASE["lr"]
    for j,b in enumerate([.9,.99,.999]):
        q=qweights(b,T); rows=[]
        for seed in SEEDS:
            z=seed_rng(55,seed).normal(size=(S,T,8))/np.sqrt(8); obs=[]
            for B in BATCH_GRID:
                W=np.concatenate([np.zeros((S,1,8)),np.cumsum(a*(z/np.sqrt(B)+.02),axis=1)],axis=1)
                M=np.einsum("t,std->sd",q,W)
                c=.5*np.einsum("t,st->s",q,np.sum((W-M[:,None,:])**2,axis=2))
                obs.append(c.mean())
            rows.append(obs)
        mean_band(ax,BATCH_GRID,rows,positive=True,color=COLORS[j],label=rf"$\beta={b:g}$")
        ax.plot(BATCH_GRID,[sum(expected_potential(a,B,b,T)) for B in BATCH_GRID],"--",color=COLORS[j],lw=1)
    ax.plot([],[],"k--",label="Exact expectation")
    ax.set(xscale="log",yscale="log",xlabel="Batch size",ylabel=r"Expected $c_T$",title="Potential: measured vs exact")
    ax.legend(fontsize=8)

def panel_directional_modes(ax):
    T=128; mem=1/(1-GRIDS["beta"]); low=[]; high=[]; coherent=[]; alternating=[]; random=[]
    for b in GRIDS["beta"]:
        q,ret,K,D,M=finite_kernel(np.full(T,b)); ev=np.linalg.eigvalsh(M)
        low.append(ev[0]); high.append(ev[-1])
        for d,out in [(np.ones(T),coherent),((-1.)**np.arange(T),alternating)]:
            out.append(float(d@K@d/(D@(d*d))))
        random.append([float(d@K@d/(D@(d*d))) for d in [seed_rng(67,seed).normal(size=T) for seed in SEEDS]])
    ax.plot(mem,low,"k--",label="C.1 exact lower"); ax.plot(mem,high,"k-.",label="C.1 exact upper")
    ax.plot(mem,coherent,color=COLORS[0],label="Coherent")
    ax.plot(mem,alternating,color=COLORS[1],label="Alternating")
    mean_band(ax,mem,np.array(random).T,positive=True,color=COLORS[2],label="Random")
    ax.set(xscale="log",yscale="log",xlabel="EMA memory (steps)",ylabel="Directional ratio",title="Direction matters at fixed horizon")
    ax.legend(fontsize=8)

def panel_nonlinear_ratio(ax):
    T=128; S=96; mem=1/(1-GRIDS["beta"])
    for j,k in enumerate([.5,1.,2.,4.]):
        rows=[]
        for seed in SEEDS:
            w=np.c_[np.zeros(S),np.cumsum(seed_rng(84,seed).normal(0,.09,(S,T)),axis=1)]
            vals=[]
            for b in GRIDS["beta"]:
                q=qweights(b,T); m=w@q; c=.5*((w-m[:,None])**2)@q
                ratio=np.abs(np.sin(k*m)-np.sin(k*w)@q)/(k*k*c)
                assert np.all(ratio<=1+1e-10)
                vals.append(ratio.mean())
            rows.append(vals)
        mean_band(ax,mem,rows,limits=(0,1),color=COLORS[j],label=f"sin({k:g}w)")
    ax.axhline(1,color=THEORY,ls="--",label="C.3 upper")
    ax.set(xscale="log",ylim=(0,1.05),xlabel="EMA memory (steps)",ylabel=r"Discrepancy / $(M c_T)$",title="Nonlinear bound tightness")
    ax.legend(fontsize=8)

def expected_affine_gain(alpha,B,b,T):
    q=qweights(b,T); t=np.arange(T+1); ret=b**np.arange(T,0,-1)
    drift=.5*8*((.02*alpha*T-.1)**2-(.02*alpha*(q@t)-.1)**2)
    noise=.5*alpha**2/B*(T-np.sum((1-ret)**2))
    return drift,noise

def panel_gain_components(ax):
    B=np.asarray(BATCH_GRID); a=BASE["lr"]; T=128
    for j,b in enumerate([.9,.99,.999]):
        v=np.array([expected_affine_gain(a,bb,b,T) for bb in B])
        ax.plot(B,v.sum(1),color=COLORS[j],marker="o",ms=3,label=f"β={b:g}: total")
        ax.plot(B,v[:,1],color=COLORS[j],ls="--",label=f"β={b:g}: noise benefit")
    ax.axhline(0,color=THEORY,ls=":",lw=1)
    ax.set(xscale="log",xlabel="Batch size",ylabel="Expected online − EMA loss",
           title="Drift cost vs noise benefit")
    ax.set_yscale("symlog",linthresh=1e-6)
    ax.legend(fontsize=6.8,ncol=2)


def panel_expected_gain(ax):
    Tgrid=GRIDS["T"]; a=BASE["lr"]; S=256; B=64
    for j,b in enumerate([.9,.99,.999]):
        rows=[]
        for seed in SEEDS:
            z=seed_rng(87,seed).normal(size=(S,512,8))/np.sqrt(8)
            noise=np.concatenate([np.zeros((S,1,8)),np.cumsum(a*z/np.sqrt(B),axis=1)],axis=1)
            vals=[]
            for h in Tgrid:
                q=qweights(b,int(h)); m=np.einsum("t,std->sd",q,noise[:,:h+1])
                vals.append(.5*np.mean(np.sum(noise[:,h]**2,axis=1)-np.sum(m*m,axis=1)))
            rows.append(vals)
        mean_band(ax,Tgrid,rows,positive=True,color=COLORS[j],label=rf"$\beta={b:g}$")
        ax.plot(Tgrid,[expected_affine_gain(a,B,b,int(h))[1] for h in Tgrid],"--",color=COLORS[j],lw=1)
    ax.plot([],[],"k--",label="Exact noise benefit")
    ax.set(xscale="log",yscale="log",xlabel="Optimizer steps",ylabel="Expected noise benefit",title="Noise benefit: theory vs data")
    ax.legend(fontsize=8)

def report(name, **values):
    CHECKS[name]=values
    print(name + ": " + "; ".join(f"{k}={v:.4g}" if isinstance(v,(float,np.floating)) else f"{k}={v}" for k,v in values.items()))


CHECKS={}

def configure_figures(*, export=False, directory="figures_theory"):
    global EXPORT_FIGURES, FIG_DIR
    EXPORT_FIGURES = bool(export)
    FIG_DIR = Path(directory)
