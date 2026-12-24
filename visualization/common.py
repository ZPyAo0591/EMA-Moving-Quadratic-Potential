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
BAND_ALPHA=.16
MIN_REAL_SEEDS=5


def mean_curve(ax,x,values,*,positive=None,limits=None,**kwargs):
    """One value per independent seed and x; arithmetic mean +/- sample SD.
    On log axes only the displayed lower edge is clipped to a positive value.
    The unmodified seed values, mean and SD are retained on the owning axes.
    """
    x=np.asarray(x,float)
    values=np.asarray(values,float)
    if values.ndim!=2 or values.shape[1]!=len(x) or values.shape[0]<2:
        raise ValueError("Expected [independent seed, x] with >=2 seeds.")
    if not np.isfinite(values).all():
        raise ValueError("Nonfinite seed values.")
    mu=values.mean(0)
    sd=values.std(0,ddof=1)
    low=mu-sd
    high=mu+sd
    if positive is None:
        positive=ax.get_yscale()=="log"
    if positive:
        if np.any(mu<=0):
            raise ValueError("Log-scale means must be positive.")
        low=np.maximum(low,mu*1e-3)
    if limits is not None:
        low=np.maximum(low,limits[0])
        high=np.minimum(high,limits[1])
    line,=ax.plot(x,mu,**kwargs)
    band=ax.fill_between(x,low,high,color=line.get_color(),alpha=BAND_ALPHA,
                         linewidth=0,label="_nolegend_",zorder=line.get_zorder()-.2)
    ax.figure.supxlabel(r"Shading: mean $\pm$ 1 SD across independent seeds", fontsize=8, color=".35")
    band.set_gid("seed_sd_band")
    line.set_gid("seed_mean")
    if not hasattr(ax, "seed_results"):
        ax.seed_results = []
    ax.seed_results.append(dict(label=line.get_label(),x=x.copy(),
                         values=values.copy(),mean=mu,sd=sd))
    return line


def mean_band(ax,x,values,**kwargs):
    return mean_curve(ax,x,values,**kwargs)


from experiments.config import BATCH_GRID, BETAS

from itertools import product
COLORS=["#0072B2","#D55E00","#009E73","#CC79A7","#E69F00","#56B4E9","#444444"]
LABELS=dict(lr="Learning rate",batch="Batch size",beta="EMA memory (steps)",T="Optimizer steps",N="Dataset size",r="Correlation / propagation",momentum="Momentum")
def qweights(b,T):
    return np.r_[b**T,(1-b)*b**np.arange(T-1,-1,-1)]


from functools import lru_cache



from pathlib import Path
from scipy.stats import t as student_t
from itertools import combinations
import os
EXPORT_FIGURES = False
FIG_DIR = Path('figures')
THEORY = '0.18'

def finite_weights(beta):
    beta=np.asarray(beta,dtype=float)
    assert beta.ndim==1 and np.all((beta>0)&(beta<1))
    B=np.cumprod(beta[::-1])[::-1]
    q=np.r_[B[0],(1-beta)*np.r_[B[1:],1.]]
    np.testing.assert_allclose(q.sum(),1,atol=2e-14)
    return q,B

def finite_kernel(beta):
    q,B=finite_weights(beta)
    beta=np.asarray(beta)
    i=np.arange(len(beta))
    K=B[np.minimum.outer(i,i)]*(1-B[np.maximum.outer(i,i)])
    D=(1-beta)*B
    M=K/np.sqrt(np.outer(D,D))
    return q,B,K,D,M

def history_stats(w,beta):
    q,B=finite_weights(beta)
    w=np.asarray(w)
    m=q@w
    centered=w-m
    cov=(centered.T*q)@centered
    increments=np.diff(w,axis=0)
    return m,.5*np.trace(cov),np.linalg.norm(m-w[-1]),B@np.linalg.norm(increments,axis=1)

def retained_response(q,r):
    H=np.empty(len(q)-1)
    H[-1]=q[-1]
    for s in range(len(H)-2,-1,-1):
        H[s]=q[s+1]+r*H[s+1]
    return H

def ci95(x,axis=0):
    x=np.asarray(x)
    n=x.shape[axis]
    m=x.mean(axis=axis)
    return m,student_t.ppf(.975,n-1)*x.std(axis=axis,ddof=1)/np.sqrt(n)

def finish(fig, name):
    if any(getattr(ax, "seed_results", []) for ax in fig.axes):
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
    return fig


def parity(ax,x,y,label=None,**kwargs):
    x,y=np.asarray(x),np.asarray(y)
    ax.scatter(x,y,label=label,**kwargs)

def diagonal(ax,x,y,log=False,label='Equality'):
    v=np.r_[np.ravel(x),np.ravel(y)]
    v=v[np.isfinite(v)]
    if log:
        v=v[v>0]
        lo,hi=v.min()*.8,v.max()*1.25
        ax.set(xscale='log',yscale='log')
    else:
        lo,hi=v.min(),v.max()
        pad=max((hi-lo)*.06,1e-12)
        lo-=pad
        hi+=pad
    ax.plot([lo,hi],[lo,hi],'--',color=THEORY,lw=1.2,label=label,zorder=1)
    ax.set(xlim=(lo,hi),ylim=(lo,hi),aspect='equal',adjustable='box')












def report(name, **values):
    print(name + ": " + "; ".join(f"{k}={v:.4g}" if isinstance(v,(float,np.floating)) else f"{k}={v}" for k,v in values.items()))
    return values



def configure_figures(*, export=False, directory="figures"):
    global EXPORT_FIGURES, FIG_DIR
    EXPORT_FIGURES = bool(export)
    FIG_DIR = Path(directory)

def plot_sweep_panel(ax, x, series, *, xlabel, ylabel, title, log_x=False, log_y=False, reference_label=False, upper=None):
    """Render supplied curves: each series has label, color, values and optional reference."""
    if log_x:
        ax.set_xscale("log")
    if log_y:
        ax.set_yscale("log")
    for row in series:
        values = np.asarray(row["values"])
        if values.ndim == 1:
            ax.plot(x, values, color=row["color"], label=row["label"])
        else:
            mean_curve(ax, x, values, color=row["color"], label=row["label"])
        if row.get("reference") is not None:
            ax.plot(x, row["reference"], color=row["color"], ls="--", lw=.9)
    if reference_label:
        ax.plot([], [], "k--", label="Exact reference")
    if upper is not None:
        ax.axhline(upper, color=THEORY, ls="--", lw=1)
    ax.set(xlabel=xlabel, ylabel=ylabel, title=title)
    ax.legend(fontsize=7,ncol=2)
