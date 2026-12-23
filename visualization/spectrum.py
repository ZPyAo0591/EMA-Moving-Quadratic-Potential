"""Spectrum utilities."""
from .common import (
    BETAS,
    COLORS,
    GRIDS,
    N_SEEDS,
    SEEDS,
    finish,
    finite_kernel,
    finite_weights,
    mean_band,
    np,
    panel_directional_modes,
    panel_nonlinear_ratio,
    plt,
    qweights,
    report,
    seed_rng,
    sweep_group,
)

def directional_dispersion():
    sweep_group('C.1 — Directional dispersion', [('T', 'beta', 'direction'), ('lr', 'beta', 'direction')], overrides={('lr', 'beta', 'direction'): panel_directional_modes})


def directional_ratio(v,beta,D):
    delta=v/np.sqrt(D); delta/=max(1.,np.max(np.abs(delta)))
    w=np.r_[0.,np.cumsum(delta)]; q,_=finite_weights(beta)
    return (q@((w-q@w)**2))/(D@(delta**2))

def fig_spectrum():
    rng=np.random.default_rng(8)
    fig,ax=plt.subplots(1,2,figsize=(10.7,4.0),layout="constrained")
    for j,(name,b) in enumerate({
        "Constant 0.90":np.full(64,.90),"Constant 0.99":np.full(64,.99),
        "Increasing":np.linspace(.8,.99,64),"Oscillating":.92+.065*np.sin(np.arange(64)/4)}.items()):
        eig=np.linalg.eigvalsh(finite_kernel(b)[-1])
        ax[0].semilogy(np.arange(1,len(eig)+1),eig,color=COLORS[j],label=name)
    ax[0].set(title="(a) History-kernel eigenspectrum",xlabel="Eigenvalue rank",
              ylabel=r"$\lambda_j(M_T)$")
    ax[0].legend()
    Ts=np.array([4,8,16,32,64,128,256]); max_err=0.; n=0
    for j,b in enumerate([.9,.99,.999]):
        lo=[]; hi=[]; lobs=[]; hobs=[]
        for T in Ts:
            beta=np.full(T,b); _,_,_,D,M=finite_kernel(beta); eig,V=np.linalg.eigh(M)
            l=directional_ratio(V[:,0],beta,D); h=directional_ratio(V[:,-1],beta,D)
            lo.append(eig[0]); hi.append(eig[-1]); lobs.append(l); hobs.append(h)
            vals=[directional_ratio(v,beta,D) for v in rng.normal(size=(18,T))]
            assert min(vals)>=eig[0]-1e-8 and max(vals)<=eig[-1]+1e-8
            max_err=max(max_err,abs(l/eig[0]-1),abs(h/eig[-1]-1)); n+=len(vals)
        np.testing.assert_allclose(lobs,lo,rtol=1e-7)
        np.testing.assert_allclose(hobs,hi,rtol=1e-7)
        col=COLORS[j]
        ax[1].loglog(Ts,lo,":",color=col,label=rf"$\beta={b:g}$")
        ax[1].loglog(Ts,hi,"--",color=col)
        ax[1].scatter(Ts,lobs,s=18,marker="o",color=col,zorder=4)
        ax[1].scatter(Ts,hobs,s=18,marker="o",color=col,zorder=4)
    ax[1].plot([],[],"k:",label="Exact lower")
    ax[1].plot([],[],"k--",label="Exact upper")
    ax[1].plot([],[],"ko",ms=4,label="Attained")
    ax[1].set(title="(b) Sharp spectral endpoints",xlabel="Horizon",ylabel="Variance / energy")
    ax[1].legend(ncol=2,fontsize=7.5)
    report("C.1 sharpness", random_directions=n,max_relative_endpoint_error=max_err)
    finish(fig,"02_spectral_sharpness")


def spectral_sharpness():
    fig_spectrum()





def conditional_moments():
    sweep_group('C.2 — Conditional moments', [('T', 'beta', 'noise'), ('batch', 'beta', 'noise')], overrides={})





def predictive_representation():
    sweep_group('C.3 — Predictive representation', [('lr', 'batch', 'representation')], overrides={('lr', 'batch', 'representation'): panel_nonlinear_ratio})


def fig_moments_prediction():
    S=512; a=.01; d=4; B=512; mem=1/(1-np.array(BETAS))
    fig,ax=plt.subplots(1,2,figsize=(10.8,4.4),layout="constrained")
    horizons=[32,128,512]; hs=GRIDS["T"]; cov_runs=[]; pred_runs=[]; max_ratio=0.
    for seed in SEEDS:
        rng=seed_rng(14,seed)
        inc=a*rng.choice([-1.,1.],size=(S,512,d))/np.sqrt(B*d)
        W=np.concatenate([np.zeros((S,1,d)),np.cumsum(inc,axis=1)],axis=1)
        cov=[]
        for T in horizons:
            w=W[:,:T+1]; c=[]
            for b in BETAS:
                q,ret=finite_weights(np.full(T,b)); avg=np.einsum("t,std->sd",q,w)
                cv=np.einsum("t,st->s",q,np.sum((w-avg[:,None,:])**2,axis=2))
                c.append(cv.mean()*B/a**2)
            cov.append(c)
        cov_runs.append(cov)
        W=np.c_[np.zeros(S),np.cumsum(rng.normal(0,.07,(S,512)),axis=1)]
        obs=[[],[],[]]
        for T0 in hs:
            w=W[:,:T0+1]; q=qweights(.99,int(T0)); m=w@q
            c=.5*((w-m[:,None])**2)@q
            for j,f in enumerate([lambda z:.5*z*z,np.sin,np.cos]):
                err=np.abs(f(m)-f(w)@q); assert np.all(err<=c+1e-10)
                obs[j].append(err.mean()); max_ratio=max(max_ratio,np.max(err/np.maximum(c,1e-30)))
            np.testing.assert_allclose(np.abs(.5*m*m-(.5*w*w)@q),c,atol=1e-12)
            np.testing.assert_allclose((2*m+1)-(2*w+1)@q,0,atol=1e-12)
        pred_runs.append(obs)
    for j,T in enumerate(horizons):
        col=COLORS[j]; ret=np.array([b**np.arange(T,0,-1) for b in BETAS])
        mean_band(ax[0],mem,np.asarray(cov_runs)[:,j],positive=True,color=col,label=f"T={T}")
        ax[0].plot(mem,(1-np.array(BETAS))*ret.sum(1),"--",color=col,lw=1)
    ax[0].plot([],[],"k--",label="C.14 lower")
    ax[0].set(xscale="log",yscale="log",xlabel="EMA memory",ylabel=r"$B E\,\mathrm{tr}(\Sigma_T)/\alpha^2$",title="(a) Covariance trace")
    ax[0].legend()
    for j,lab in enumerate(["Quadratic (attains C.3)","Sine","Cosine"]):
        mean_band(ax[1],hs,np.asarray(pred_runs)[:,j],positive=True,color=COLORS[j],label=lab)
    ax[1].set(xscale="log",yscale="log",title="(b) Predictive representation",xlabel="Horizon",ylabel="Mean prediction discrepancy")
    ax[1].legend()
    report("C.3 representation",seeds=N_SEEDS,max_pathwise_ratio=max_ratio)
    finish(fig,"03_moments_prediction")


def moments_prediction():
    fig_moments_prediction()
