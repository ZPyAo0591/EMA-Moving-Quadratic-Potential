import math

import numpy as np
import yaml


def read_config(path):
    with open(path, encoding="utf-8") as stream:
        return yaml.safe_load(stream)


def finite_weights(beta):
    beta = np.asarray(beta, dtype=float)
    retention = np.cumprod(beta[::-1])[::-1]
    return np.r_[retention[0], (1-beta)*np.r_[retention[1:], 1.]]


def finite_kernel(beta):
    beta = np.asarray(beta, dtype=float)
    B = np.cumprod(beta[::-1])[::-1]
    i = np.arange(len(beta))
    K = B[np.minimum.outer(i, i)]*(1-B[np.maximum.outer(i, i)])
    D = (1-beta)*B
    return K / np.sqrt(np.outer(D, D))


def load_dynamics(config="configs/theory_verification/optimization_dynamics.yaml"):
    spec = read_config(config)
    case = spec["cases"]["time_varying_tracking"]
    T = case["T"]
    t = np.arange(T)
    schedules = {}
    for name, s in case["schedules"].items():
        if name == "constant":
            beta = np.full(T, s["beta"])
        elif name in ("increasing", "decreasing"):
            beta = np.linspace(s["start"], s["end"], T)
        elif name == "piecewise":
            beta = np.where(t < s["switch_step"], s["before"], s["after"])
        else:
            beta = s["center"] + s["amplitude"]*np.sin(t/s["period_scale"])
        schedules[name] = beta
    paths = []
    for seed in spec["seeds"]:
        rng = np.random.default_rng(seed)
        inc = np.c_[.025+.025*np.cos(t/10), .028*np.sin(t/12)] + rng.normal(0, .018, (T, 2))
        paths.append(np.vstack([np.zeros(2), np.cumsum(inc, axis=0)]))
    result = {}
    for name, beta in schedules.items():
        lag, bound, potential = [], [], []
        for w in paths:
            m = w[0].copy()
            U = c = 0.
            rows = []
            for k, b in enumerate(beta):
                pre = np.sum((m-w[k+1])**2)
                m = b*m + (1-b)*w[k+1]
                U = b*(U+np.linalg.norm(w[k+1]-w[k]))
                c = b*c + b*(1-b)*pre/2
                q = finite_weights(beta[:k+1])
                direct = np.sum(q*np.sum((w[:k+2]-q@w[:k+2])**2, axis=1))/2
                np.testing.assert_allclose(c, direct, atol=1e-12)
                rows.append((np.linalg.norm(m-w[k+1]), U, c))
            l, u, c = np.array(rows).T
            assert np.all(l <= u+1e-12)
            lag.append(l); bound.append(u); potential.append(c)
        eig = np.linalg.eigvalsh(finite_kernel(beta))
        result[name] = dict(beta=beta, lag=np.array(lag), bound=np.array(bound),
                            potential=np.array(potential), eigenvalues=eig)
    return dict(step=t+1, schedules=result)


def _ns_poly(X, steps=5):
    """5-step quintic Newton-Schulz orthogonalization (NS-Muon surrogate)."""
    a, b, c = 3.4445, -4.7750, 2.0315
    norm = np.linalg.norm(X)
    if norm < 1e-12:
        return np.zeros_like(X)
    Y = X / (norm + 1e-7)
    for _ in range(steps):
        A = Y @ Y.T
        B = b * A + c * (A @ A)
        Y = a * Y + B @ Y
    return Y


def load_optimizer_maps(perturbations=None, eps=1e-2, momentum=.9, ns_steps=5):
    h = np.geomspace(1e-8, 1., 60) if perturbations is None else np.asarray(perturbations)
    # Finite-step Newton-Schulz sensitivity around a full-rank base matrix with perturbation h.
    base = np.array([[0.35, 0.08], [-0.06, 0.28]])
    E = np.array([[1.0, 0.0], [0.0, -1.0]]) / np.sqrt(2.0)
    f0 = _ns_poly(base, steps=ns_steps)
    ns_sens = np.array([np.linalg.norm(_ns_poly(base + hv * E, steps=ns_steps) - f0) / hv for hv in h])
    # Opposite rank-one gradients, with zero previous optimizer state.
    return dict(h=h, sensitivity={
        "SGD": np.ones_like(h),
        "Momentum": np.full_like(h, 1-momentum),
        "NS-Muon (finite NS)": ns_sens,
        "Adam (first step)": 1/(h+eps),
        "Sign / normalized / polar": 1/h,
    })


def load_functional(config="configs/theory_verification/functional_approximation.yaml"):
    spec = read_config(config)
    T, beta = spec["base"]["T"], spec["base"]["beta"]
    q = finite_weights(np.full(T, beta))
    scales = np.asarray(spec["cases"]["curvature"]["curvature_scales"])
    drifts = np.asarray(spec["cases"]["risk_decomposition"]["drift_scales"])
    errors, bounds, risks = [], [], []
    for seed in spec["seeds"]:
        rng = np.random.default_rng(seed)
        w = np.cumsum(rng.normal(0, .04, T+1))
        variance = q@((w-q@w)**2)
        errors.append([abs(np.sin(k*(q@w))-q@np.sin(k*w)) for k in scales])
        bounds.append(scales**2*variance/2)
        rows = []
        for drift in drifts:
            z = w + drift*np.linspace(1, 0, T+1)
            f = np.sin(z)
            pred, ensemble = np.sin(q@z), q@f
            risk = lambda v: .5*v**2
            A = risk(pred)-risk(ensemble)
            J = q@risk(f)-risk(ensemble)
            P = q@risk(f)-risk(f[-1])
            change = risk(pred)-risk(f[-1])
            np.testing.assert_allclose(change, A-J+P, atol=1e-14)
            rows.append([A, -J, P, change])
        risks.append(rows)
    ar = spec["cases"]["correlated_history"]
    rho = np.asarray(ar["rho_values"])
    distance = np.abs(np.subtract.outer(np.arange(T+1), np.arange(T+1)))
    ratios = {}
    for b in ar["decays"]:
        weights = finite_weights(np.full(T, b))
        ratios[b] = [weights@(r**distance)@weights for r in rho]
    return dict(scales=scales, errors=np.array(errors), bounds=np.array(bounds),
                drifts=drifts, risks=np.array(risks), rho=rho, ratios=ratios)


def retained_response(q, r):
    H = np.empty(len(q)-1)
    H[-1] = q[-1]
    for s in range(len(H)-2, -1, -1):
        H[s] = q[s+1] + r*H[s+1]
    return H


def load_generalization(N=64, r=.8, horizons=None, decays=(0., .9, .99, .999)):
    horizons = np.unique(np.geomspace(1, 4096, 65).astype(int)) if horizons is None else np.asarray(horizons)
    result = {}
    for beta in decays:
        gap, risk = [], []
        for T in horizons:
            q = finite_weights(np.full(T, beta))
            rho = q @ r**np.arange(T+1)
            H = retained_response(q, r)
            gap.append((1-rho)/N)
            risk.append(.5*((1-rho)**2/N+(1-r)**2*(1-1/N)*(H@H)))
        ages = np.arange(80)
        H = retained_response(finite_weights(np.full(150, beta)), .92)
        result[beta] = dict(gap=np.array(gap), risk=np.array(risk), exposure=H[::-1][:80]/.92**ages)
    return dict(horizons=horizons, ages=ages, curves=result)


def load_sampling(N=128, batch=8, epochs=8, lr=.1, repetitions=128,
                  seeds=(0, 1, 2, 3, 4), decays=(0., .9, .99, .999)):
    if N % batch:
        raise ValueError("N must be divisible by batch")
    T = epochs*N//batch
    beta = np.asarray(decays)[:, None]
    results = {}
    for sampling in ("wr", "rr"):
        risk, gap, sensitivity = [], [], []
        for seed in seeds:
            rng = np.random.default_rng(seed)
            y = rng.choice([-1., 1.], (repetitions, N))
            w = np.zeros(repetitions)
            m = np.zeros((len(beta), repetitions))
            d = np.zeros_like(w)
            dm = np.zeros_like(m)
            rr, gg, ss = [], [], []
            for epoch in range(epochs):
                indices = (rng.integers(N, size=(repetitions, N)) if sampling == "wr"
                           else np.argsort(rng.random((repetitions, N)), axis=1))
                for start in range(0, N, batch):
                    ids = indices[:, start:start+batch]
                    w = (1-lr)*w+lr*y[np.arange(repetitions)[:, None], ids].mean(1)
                    # Exact response to flipping the first sample, with coupled indices.
                    d = (1-lr)*d + 2*lr*(ids == 0).sum(1)/batch
                    m = beta*m+(1-beta)*w
                    dm = beta*dm+(1-beta)*d
                rr.append(.5*np.mean(m*m, axis=1))
                gg.append(np.mean(m*y.mean(1), axis=1))
                ss.append(np.mean(dm, axis=1))
            risk.append(np.array(rr).T); gap.append(np.array(gg).T); sensitivity.append(np.array(ss).T)
        results[sampling] = dict(risk=np.array(risk), gap=np.array(gap), sensitivity=np.array(sensitivity))
    return dict(epoch=np.arange(1, epochs+1), decays=decays, results=results)


def quadratic_moments_grid(lrs, mem, T, H=(1., 8.), w0=(1., 1.)):
    a = np.asarray(lrs, float)[:, None, None]
    h = np.asarray(mem, float)[None, :, None]
    H = np.asarray(H, float)[None, None, :]
    b, r = 1-1/h, 1-a*H
    if np.any(np.abs(r) >= 1) or np.any(h < 1):
        raise ValueError("Use stable learning rates and memory >= 1")
    mw = np.broadcast_to(w0, (len(lrs), 1, len(w0))).copy()
    mm = np.broadcast_to(w0, (len(lrs), len(mem), len(w0))).copy()
    vw, vm, cov = np.zeros_like(mw), np.zeros_like(mm), np.zeros_like(mm)
    for _ in range(T):
        mw = r*mw
        mm = b*mm+(1-b)*mw
        vw = r*r*vw+a*a
        cross = r*cov
        vm = b*b*vm+(1-b)**2*vw+2*b*(1-b)*cross
        cov = b*cross+(1-b)*vw
    return (.5*np.sum(H*mw**2, axis=-1), .5*np.sum(H*vw, axis=-1),
            .5*np.sum(H*mm**2, axis=-1), .5*np.sum(H*vm, axis=-1))


def load_quadratic_landscape(lrs=None, memory=None, batches=(16, 64, 512), horizons=(512, 4096)):
    lrs = np.geomspace(1e-4, .1, 60) if lrs is None else np.asarray(lrs)
    memory = np.geomspace(1, 30000, 80) if memory is None else np.asarray(memory)
    result = {}
    for T in horizons:
        bo, vo, be, ve = quadratic_moments_grid(lrs, memory, T)
        for B in batches:
            online, ema = bo+vo/B, be+ve/B
            result[T, B] = (ema-online)/(ema+online)
    return dict(lrs=lrs, memory=memory, batches=batches, horizons=horizons, risk=result)


def load_calibration(N=50000, batch=128, T=4000):
    from tools.ema import calibrated_update_weight, gamma_regret
    ratio = np.geomspace(1, 10000, 100)
    sizes = np.maximum(2, np.round(ratio*batch).astype(int))
    memory = np.array([1/calibrated_update_weight(int(n), batch) for n in sizes])
    t = np.arange(T)
    lr = np.where(t < T//2, 1., .5*(1+np.cos(np.pi*(t-T//2)/(T-T//2))))
    delta = calibrated_update_weight(N, batch)
    a = np.sqrt(lr / np.maximum.accumulate(lr))
    clock = np.cumsum(a)
    early = a / clock
    late_risk = (a / clock) * np.sqrt(delta * clock)
    late_regret = (a / clock) * gamma_regret(N, batch) * np.sqrt(delta * clock)
    rates = {
        "risk_minimax": np.minimum(1.0, np.maximum(early, late_risk)),
        "regret_minimax": np.minimum(1.0, np.maximum(early, late_regret)),
    }
    return dict(ratio=sizes/batch, memory=memory, step=t+1, lr=lr, rates=rates)


def load_spectral_endpoints(config="configs/theory_verification/optimization_dynamics.yaml"):
    spec = read_config(config)["cases"]["historical_spectrum"]
    horizons = spec["horizons"]
    results = {}
    for beta in spec["decays"]:
        ratios, eigenvalues = [], []
        for T in horizons:
            b = np.full(T, beta)
            B = np.cumprod(b[::-1])[::-1]
            D = (1-b)*B
            q = finite_weights(b)
            eig, vectors = np.linalg.eigh(finite_kernel(b))
            values = []
            for i in (0, -1):
                increments = vectors[:, i]/np.sqrt(D)
                w = np.r_[0., np.cumsum(increments)]
                V = q@((w-q@w)**2)
                E = D@(increments**2)
                values.append(V/E)
            np.testing.assert_allclose(values, eig[[0, -1]], rtol=1e-7, atol=1e-9)
            ratios.append(values)
            eigenvalues.append(eig[[0, -1]])
        results[beta] = dict(ratios=np.array(ratios), eigenvalues=np.array(eigenvalues))
    return dict(horizons=horizons, results=results)


def load_one_epoch(sizes=(64, 128, 256, 512, 1024), batch=8, lr=.2,
                   epochs=12, repetitions=24, seeds=(0, 1, 2, 3, 4),
                   memory_epochs=(.125, .25, .5, 1., 2., 4., 8.)):
    memory_epochs = np.asarray(memory_epochs)
    results = {}
    for N in sizes:
        if N % batch:
            raise ValueError("N must be divisible by batch")
        beta = (1-1/np.maximum(1, memory_epochs*N/batch))[:, None]
        risk, sensitivity = [], []
        for seed in seeds:
            rng = np.random.default_rng(seed)
            y = rng.choice([-1., 1.], (repetitions, N))
            w = np.zeros(repetitions)
            d = np.zeros((repetitions, N))
            m = np.zeros((len(beta), repetitions))
            dm = np.zeros((len(beta), repetitions, N))
            for _ in range(epochs*N//batch):
                ids = rng.integers(N, size=(repetitions, batch))
                w = (1-lr)*w+lr*y[np.arange(repetitions)[:, None], ids].mean(1)
                d *= 1-lr
                np.add.at(d, (np.arange(repetitions)[:, None], ids), 2*lr/batch)
                m = beta*m+(1-beta)*w
                dm = beta[:, :, None]*dm+(1-beta[:, :, None])*d
            risk.append(np.mean(m*m, axis=1)/np.mean(w*w))
            sensitivity.append(dm.max(2).mean(1)/d.max(1).mean())
        results[N] = dict(risk=np.array(risk), sensitivity=np.array(sensitivity))
    return dict(memory_epochs=memory_epochs, results=results)
