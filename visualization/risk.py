"""Risk utilities."""
from .common import (
    BETAS,
    COLORS,
    N_SEEDS,
    SEEDS,
    THEORY,
    diagonal,
    finish,
    finite_kernel,
    finite_weights,
    mean_band,
    mean_curve,
    np,
    panel_expected_gain,
    panel_gain_components,
    plt,
    qweights,
    report,
    seed_rng,
    sweep_group,
)

def risk_decomposition():
    sweep_group('D.1 — Risk decomposition', [('T', 'beta', 'progress'), ('T', 'beta', 'diversity'), ('lr', 'batch', 'gain')], overrides={('lr', 'batch', 'gain'): panel_gain_components})





def expected_risk():
    sweep_group('D.2 — Expected risk', [('T', 'beta', 'risk'), ('batch', 'beta', 'risk'), ('T', 'batch', 'gain')], overrides={('T', 'batch', 'gain'): panel_expected_gain})


def risk_demo():
    T=160; S=100; betas=np.r_[.8,.9,.95,.98,.99,.995,.999]; mem=1/(1-betas)
    regimes=[("Slow drift",.25,.50),("Moderate drift",.50,.80),("Fast drift",.80,1.05)]
    data=np.empty((N_SEEDS,len(regimes),S,len(betas),8)); loss=lambda z:.5*(z-1.2)**2
    for si,seed in enumerate(SEEDS):
        rng=seed_rng(29,seed)
        for ri,(_,dl,dh) in enumerate(regimes):
            for k in range(S):
                drift=rng.uniform(dl,dh); noise=rng.uniform(.025,.23)
                w=np.r_[0.,np.clip(drift*(1-np.exp(-np.arange(1,T+1)/35))+rng.normal(0,noise,T),-.8,1.3)]
                f=w+.2*w*w; s=1+.4*w.min(); ss=1+.4*w.max()
                for j,b in enumerate(betas):
                    q=qweights(b,T); m=q@w; fm=m+.2*m*m; fb=q@f; c=.5*q@((w-m)**2)
                    p=q@loss(f)-loss(f[-1]); D=q@loss(f)-loss(fb); R=loss(fm)-loss(fb); gap=loss(fm)-loss(f[-1]); a=.4*max(abs(fm-1.2),abs(fb-1.2)); bound=a*c
                    lo=(s*s-a)*c-p; hi=(ss*ss+a)*c-p
                    assert abs(gap-p+D-R)<1e-12 and abs(R)<=bound+1e-12 and lo-1e-12<=-gap<=hi+1e-12
                    data[si,ri,k,j]=p,D,R,gap,bound,lo,hi,c
    p,D,R,g,b,lo,hi,c=np.moveaxis(data,-1,0)
    fig,axs=plt.subplots(2,2,figsize=(10.8,7.6),layout="constrained"); ax=axs.ravel()
    for j,(v,lab) in enumerate([(p,"Progress"),(-D,"Negative diversity"),(R,"Residual"),(g,"EMA - online")]):
        mean_curve(ax[0],mem,v.mean((1,2)),color=COLORS[j],label=lab)
    ax[0].axhline(0,color=THEORY,lw=.8)
    ax[0].set(xscale="log",xlabel="EMA memory",ylabel="Mean signed loss difference",title="(a) Risk components")
    ax[0].set_yscale("symlog",linthresh=.002); ax[0].legend()
    for j,(label,_,_) in enumerate(regimes):
        col=COLORS[j]
        mean_curve(ax[1],mem,-g[:,j].mean(1),color=col,label=label)
        ax[1].plot(mem,lo[:,j].mean((0,1)),"--",color=col,lw=1)
        ax[1].plot(mem,hi[:,j].mean((0,1)),":",color=col,lw=1)
    ax[1].plot([],[],"k--",label="D.5 lower")
    ax[1].plot([],[],"k:",label="D.5 upper")
    ax[1].axhline(0,color=".55",lw=.8)
    ax[1].set(xscale="log",xlabel="EMA memory",ylabel="Mean online - EMA loss",title="(b) Drift-dependent risk bounds")
    ax[1].legend(ncol=2,fontsize=7.5)
    good=D-p-b>0; bad=D-p+b<0; observed=-g>0
    assert np.all(observed[good]) and np.all(~observed[bad])
    from matplotlib.colors import LogNorm
    h=np.broadcast_to(mem,b.shape); mask=(b>0)&(np.abs(R)>0)
    x=b[mask]; y=np.abs(R)[mask]
    sc=ax[2].scatter(x,y,c=h[mask],norm=LogNorm(vmin=mem.min(),vmax=mem.max()),
                     cmap="viridis",marker="o",s=6,alpha=.5,linewidths=0,rasterized=True)
    diagonal(ax[2],x,y,log=True,label="D.4 upper")
    ax[2].set(title="(c) Residual bound",xlabel=r"$m_\nu c_T$",ylabel=r"$|R_T|$")
    ax[2].legend(loc="upper left",fontsize=7)
    cax=ax[2].inset_axes([.10,.53,.035,.30]); cb=fig.colorbar(sc,cax=cax)
    cb.set_label("Memory",fontsize=7); cb.ax.tick_params(labelsize=6)
    for j,(label,_,_) in enumerate(regimes):
        mean_band(ax[3],mem,observed[:,j].mean(1),limits=(0,1),color=COLORS[j],label=label)
        mean_band(ax[3],mem,good[:,j].mean(1),limits=(0,1),color=COLORS[j],ls="--")
    ax[3].plot([],[],"k--",label="Certified"); ax[3].plot([],[],"k-",label="Observed")
    ax[3].set(xscale="log",ylim=(-.02,1.02),title="(d) Improvement frequency",
              xlabel="EMA memory",ylabel="Fraction of histories")
    ax[3].legend(fontsize=7.5,ncol=2)
    report("D.1 decomposition and certificate",paths=g.size,
           max_bookkeeping_error=np.max(np.abs(g-p+D-R)),
           max_residual_ratio=np.max(np.abs(R)/np.maximum(b,1e-30)),
           certified_improvement=int(good.sum()),certified_degradation=int(bad.sum()))
    finish(fig,"04_risk_decomposition")


def nonlinear_risk():
    risk_demo()





def correlated_history():
    sweep_group('D.3 — Correlated history', [('r', 'beta', 'ar'), ('T', 'r', 'ar'), ('T', 'beta', 'ar')], overrides={})


def spectral_demo():
    fig,axs=plt.subplots(2,2,figsize=(10.8,7.3),layout="constrained"); ax=axs.ravel()
    h=np.geomspace(1,1e4,120); b=1-1/h
    for r in [0.,.5,.9,.99]:
        chi=(1-b)/(1+b)*(1+b*r)/(1-b*r)
        ax[0].plot(h,chi,label=f"r={r:g}")
    for a in [1.2,1.5,2.,3.]:
        lam=np.arange(1,1001,dtype=float)**(-a); lr=.3
        r=1-lr*lam; v=lr/(2-lr*lam)
        chi=(1-b[:,None])/(1+b[:,None])*(1+b[:,None]*r)/(1-b[:,None]*r)
        ratio=(chi@v)/v.sum()
        ax[1].plot(h,ratio,label=f"a={a:g}")
        ax[2].plot(h,-np.gradient(np.log(ratio),np.log(h)),label=f"a={a:g}")
    for j,speed in enumerate([.00001,.0001,.001]):
        r=.95; chi=(1-b)/(1+b)*(1+b*r)/(1-b*r)
        risk=speed*(h-1)+.02*chi
        ax[3].plot(h,risk,color=COLORS[j],label=f"v={speed:g}")
        ax[3].scatter(h[risk.argmin()],risk.min(),s=18,color=COLORS[j],marker="o")
    for i,(a,title,y) in enumerate(zip(ax,["AR variance ratio","Finite spectrum","Local log slope","Lag–variance trade-off"],["Ratio","Risk ratio","Exponent","Risk"])):
        a.set(xscale="log",xlabel="EMA memory",ylabel=y,title=f"({chr(97+i)}) {title}"); a.legend()
    for i in [0,1,3]: ax[i].set_yscale("log")
    finish(fig,"correlated_spectral_tradeoff")


def lag_variance():
    spectral_demo()


def fig_expected_correlated():
    S=4096; betas=np.array(BETAS); mem=1/(1-betas)
    fig,ax=plt.subplots(1,2,figsize=(11.6,4.5),layout="constrained")
    a=.02
    # Shared independent-increment histories across horizons and decays within each seed.
    W=np.stack([np.c_[np.zeros(S),np.cumsum(a*seed_rng(72,seed).choice([-1.,1.],(S,512)),axis=1)] for seed in SEEDS])
    for j,T in enumerate([32,128,512]):
        w=W[:,:,:T+1]; t=np.arange(T+1); ms=[]; los=[]; his=[]
        for b in betas:
            q,ret=finite_weights(np.full(T,b)); p=.5*a*a*(q@t-T)
            C_lo=.5*a*a*((1-b)*ret).sum(); C_hi=.5*a*a*np.sum(ret*(1-ret))
            g=.5*(w[:,:,-1]**2-(w@q)**2)
            ms.append(g.mean(1)); los.append(C_lo-p); his.append(C_hi-p)
        col=COLORS[j]
        mean_curve(ax[0],mem,np.array(ms).T,color=col,label=f"T={T}")
        ax[0].plot(mem,los,"--",color=col,lw=1); ax[0].plot(mem,his,":",color=col,lw=1)
    ax[0].plot([],[],"k--",label="D.13 lower")
    ax[0].plot([],[],"k:",label="D.13 upper")
    ax[0].set(xscale="log",title="(a) Independent increments",xlabel="EMA memory",ylabel="Expected improvement")
    ax[0].legend(ncol=2,fontsize=7.5)
    T=128; t=np.arange(T+1); V=.04; speed=.001; target=.35; drift=speed*t
    A=max(abs(drift.min()-np.sqrt(V)-target),abs(drift.max()+np.sqrt(V)-target))
    for j,r in enumerate([0.,.7,.95]):
        Z=[]
        for seed in SEEDS:
            rng=seed_rng(73,seed,j)
            z=np.empty((S,T+1)); z[:,0]=rng.choice([-1.,1.],S)*np.sqrt(V)
            z[:,1:]=z[:,:1]*np.cumprod(np.where(rng.random((S,T))<(1-r)/2,-1.,1.),axis=1)
            Z.append(z)
        z=np.asarray(Z); w=z+drift; means=[]; lo=[]; hi=[]; th=[]; chi_emp=[]; chi_th=[]
        for b in betas:
            q,ret,K,D,M=finite_kernel(np.full(T,b)); ac=np.correlate(q,q,"full")[T:]
            chi=ac[0]+2*(ac[1:]@r**np.arange(1,T+1)); tau=ret.sum()
            g=.5*((w[:,:,-1]-target)**2-(w@q-target)**2); means.append(g.mean(1))
            lo.append(.5*V*(1-chi)-A*speed*tau); hi.append(.5*(V*(1-chi)+speed**2*K.sum())+A*speed*tau)
            th.append(.5*((drift[-1]-target)**2-(q@drift-target)**2+V*(1-chi)))
            chi_emp.append(np.mean((z@q)**2)/V); chi_th.append(chi)
        col=COLORS[j]
        mean_curve(ax[1],mem,np.asarray(means).T,color=col,label=f"r={r:g}")
        ax[1].plot(mem,lo,"--",color=col,lw=.9); ax[1].plot(mem,hi,":",color=col,lw=.9)
        # Exact expectation is numerically compared, not drawn over the seed mean.
        report(f"D.3 r={r:g}",max_abs_kernel_MC_error=np.max(np.abs(np.array(chi_emp)-chi_th)),
               max_abs_risk_MC_error=np.max(np.abs(np.mean(means,axis=1)-th)))
    ax[1].plot([],[],"k--",label="D.24 lower"); ax[1].plot([],[],"k:",label="D.24 upper")
    ax[1].axhline(0,color=".6",lw=.8)
    ax[1].set(xscale="log",title="(b) Correlated histories",xlabel="EMA memory",ylabel="Expected improvement")
    ax[1].legend(ncol=2,fontsize=7.5)
    finish(fig,"09_expected_correlated")


def expected_correlated():
    fig_expected_correlated()
