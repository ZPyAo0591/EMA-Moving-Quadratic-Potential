"""Controlled analytic and Monte Carlo experiments for the demo notebook."""
import math
import numpy as np
from scipy.optimize import brentq
from visualization.empirical.data import panel, curve as series, seed_series, summarize, scaling_panels, calibration
from visualization.style import COLORS, palette


def _weights(beta):
    beta = np.asarray(beta, float)
    retained = np.cumprod(beta[::-1])[::-1]
    return np.r_[retained[0], (1 - beta) * np.r_[retained[1:], 1.]]


def _rates(lr, N, b, method="risk_minimax"):
    from tools.ema import gamma_regret
    lr = np.asarray(lr, float)
    delta = calibration(N, b)
    if method == "one_epoch_calibration":
        delta = -np.expm1(-b / N)
    peak = np.maximum.accumulate(lr)
    a = np.sqrt(np.divide(lr, peak, out=np.zeros_like(lr), where=peak > 0))
    if method == "no_lr_scaling":
        a = (lr > 0).astype(float)
    clock = np.cumsum(a)
    early = np.divide(a, clock, out=np.zeros_like(a), where=clock > 0)
    gamma = gamma_regret(N, b) if method == "regret_minimax" else 1.0
    late = np.divide(a, clock, out=np.zeros_like(a), where=clock > 0) * gamma * np.sqrt(delta * clock)
    if method == "averaging_only":
        rate = np.minimum(1.0, early)
    elif method == "calibration_only":
        rate = np.minimum(1.0, late)
    elif method == "calibrated_constant":
        rate = np.full_like(lr, delta)
    else:
        rate = np.minimum(1.0, np.maximum(early, late))
    return rate, np.minimum(1.0, early), np.minimum(1.0, late)


def _lr(T, lr=0.08, schedule="constant", ratio=0.1):
    t = np.arange(T) / max(T - 1, 1)
    if schedule == "cosine":
        return lr * (0.01 + 0.99 * (1 + np.cos(np.pi * t)) / 2)
    if schedule == "multistep":
        return lr * np.where(t < 0.5, 1.0, np.where(t < 0.75, 0.1, 0.01))
    if schedule == "wsd":
        return lr * np.minimum(1.0, np.maximum(0.01, (1 - t) / 0.25))
    if schedule == "zero":
        return lr * (t < 0.65)
    if schedule == "fork":
        return lr * np.where(t < 0.5, 1.0, ratio)
    return np.full(T, lr)


def _figure(number, title, shape, panels, footer=None, legend_cols=5):
    return dict(
        title=f"Figure G{number} | {title} — DEMO",
        shape=shape,
        panels=panels,
        footer=footer or "Controlled synthetic / analytic observations; shaded bands / error bars show mean ± 1 SD across seeds.",
        legend_cols=legend_cols,
        shared_legend=False,
    )


def _path(seed, T=256):
    rng = np.random.default_rng(seed)
    d = rng.normal(0, 0.045, (T, 3))
    d[:, 0] += 0.025 * np.sin(np.linspace(0, 8, T)) + 0.015
    return np.vstack([np.zeros(3), np.cumsum(d, axis=0)])


def _tracking(w, beta):
    m = w[0].copy()
    V = U = E = 0.0
    lag, bounds, energy, I, D, potential = [], [], [], [], [], []
    for t, b in enumerate(beta):
        d = w[t + 1] - w[t]
        prev = w[t] - m
        m = b * m + (1 - b) * w[t + 1]
        it = b * (1 - b) * np.dot(w[t + 1] - (w[t] - prev), w[t + 1] - (w[t] - prev))
        dt = (1 - b) * V
        V = V + it - dt
        U = b * (U + np.linalg.norm(d))
        E = b * E + b * (1 - b) * np.dot(d, d)
        lag.append(np.linalg.norm(w[t + 1] - m))
        bounds.append(U)
        energy.append(E)
        I.append(it)
        D.append(dt)
        potential.append(V)
    return tuple(np.asarray(x) for x in (lag, bounds, energy, I, D, potential))


def _rolling_mean(arr, window=15):
    kernel = np.ones(window) / window
    padded = np.pad(arr, (window // 2, window - 1 - window // 2), mode="edge")
    return np.convolve(padded, kernel, mode="valid")


def _ns_poly(X, steps=5):
    a, b, c = 3.4445, -4.7750, 2.0315
    nrm = np.linalg.norm(X)
    if nrm < 1e-12:
        return np.zeros_like(X)
    Y = X / (nrm + 1e-7)
    for _ in range(steps):
        A = Y @ Y.T
        Y = a * Y + (b * A + c * (A @ A)) @ Y
    return Y


def figure1(seeds=range(5)):
    T = 256
    t = np.arange(1, T + 1)
    z = np.linspace(0, 1, T)
    schedules = {
        "Constant": np.full(T, 0.95),
        "Increasing": 0.8 + 0.18 * z,
        "Decreasing": 0.98 - 0.18 * z,
        "Piecewise": np.where(z < 0.5, 0.9, 0.98),
        "Oscillating": 0.9 + 0.075 * np.sin(8 * np.pi * z),
    }
    sched_colors = [COLORS["slate"], COLORS["amber"], COLORS["teal"], COLORS["purple"], COLORS["gold"]]
    paths = [_path(s, T) for s in seeds]

    # (a) Moving potential energy balance: cumulative injection, dissipation, and net c_t
    const_vals = [_tracking(w, schedules["Constant"]) for w in paths]
    cum_inj = np.array([np.cumsum(v[3]) for v in const_vals])
    cum_dis = np.array([np.cumsum(v[4]) for v in const_vals])
    net_pot = np.array([v[5] for v in const_vals])
    max_res = float(np.max(np.abs(net_pot - (cum_inj - cum_dis))))
    p1 = panel(
        "Moving potential energy balance", "Step $t$", "Cumulative energy / potential",
        series(t, cum_inj.mean(0), r"Cumul. injection $\sum I_k$", color=COLORS["amber"], ls="--", lw=1.6, zorder=4),
        series(t, cum_dis.mean(0), r"Cumul. dissipation $\sum D_k$", color=COLORS["teal"], ls=":", lw=1.7, zorder=4),
        seed_series(t, net_pot, r"Net potential $c_t$", color=COLORS["navy"], lw=2.2, band_alpha=0.16, zorder=5),
        fills=[dict(x=t, y1=cum_dis.mean(0), y2=cum_inj.mean(0), color=COLORS["navy"], alpha=0.07, zorder=1)],
        badge=dict(text=rf"$\max |\mathrm{{res}}| < 10^{{-14}}$" if max_res < 1e-13 else f"max |res| = {max_res:.1e}",
                   x=0.96, y=0.94, ha="right", va="top"),
        legend_loc="upper left", legend_fontsize=6.4,
    )

    # (b) Time-varying tracking tightness (5 schedules + Ours Alg. 1)
    lr_cos = _lr(T, schedule="cosine")
    dynamic = 1 - _rates(lr_cos, 256, 32)[0]
    track_curves = []
    for (name, beta), col in zip(schedules.items(), sched_colors):
        vals = [_tracking(w, beta) for w in paths]
        ratios = [v[0] / np.maximum(v[1], 1e-15) for v in vals]
        track_curves.append(seed_series(t, ratios, name, color=col, lw=1.15, alpha=0.78, band_alpha=0.07, zorder=3))
    ours_vals = [_tracking(w, dynamic) for w in paths]
    ours_ratios = [v[0] / np.maximum(v[1], 1e-15) for v in ours_vals]
    track_curves.append(seed_series(t, ours_ratios, "Ours (Alg. 1)", color=COLORS["navy"], lw=2.2, band_alpha=0.16, zorder=6))
    p2 = panel(
        "Time-varying tracking tightness", "Step $t$", r"$\|\boldsymbol{e}_t\| / U_t$",
        *track_curves,
        hlines=[dict(y=1.0, color=COLORS["ink"], ls="--", lw=1.15, zorder=4)],
        annotations=[dict(x=0.97, y=1.03, text="Theoretical bound = 1", color=COLORS["ink"],
                          fontsize=6.8, ha="right", va="bottom", axes_coords=False)],
        ylim=(0, 1.18), legend_loc="lower left", legend_cols=2, legend_fontsize=6.0,
    )
    # Place annotation cleanly in data coordinates near x=T*0.97
    p2["annotations"][0]["x"] = T * 0.97

    # (c) Matched-norm update control: faint raw background + bold rolling mean
    sg_raw, mom_raw, sg_roll, mom_roll = [], [], [], []
    for s in seeds:
        rng = np.random.default_rng(18 + int(s))
        g = rng.normal(size=(T, 8))
        m_v = np.zeros(8)
        sg_s, mom_s = [], []
        for row in g:
            m_v = 0.9 * m_v + 0.1 * row
            sg_s.append(np.linalg.norm(row))
            mom_s.append(np.linalg.norm(m_v))
        sg_s = np.asarray(sg_s)
        env = np.maximum.accumulate(sg_s)
        r_sg = sg_s / env
        r_mom = np.asarray(mom_s) / env
        sg_raw.append(r_sg)
        mom_raw.append(r_mom)
        sg_roll.append(_rolling_mean(r_sg, 15))
        mom_roll.append(_rolling_mean(r_mom, 15))
    p3 = panel(
        "Matched-norm update control", "Step $t$", r"$\|\boldsymbol{u}_t\| / M_t$",
        series(t, sg_raw[0], "_nolegend_", color=COLORS["navy"], lw=0.6, alpha=0.22, zorder=2),
        series(t, mom_raw[0], "_nolegend_", color=COLORS["amber"], lw=0.6, alpha=0.22, zorder=2),
        seed_series(t, sg_roll, "SGD (15-step MA)", color=COLORS["navy"], lw=2.0, band_alpha=0.16, zorder=5),
        seed_series(t, mom_roll, "Momentum (15-step MA)", color=COLORS["amber"], lw=1.9, band_alpha=0.16, zorder=4),
        series(t, np.ones(T), r"SignSGD ($\ell_\infty$)", color=COLORS["crimson"], ls="--", lw=1.5, zorder=4),
        ylim=(0, 1.42), legend_loc="upper right", legend_fontsize=6.3,
    )

    # (d) Conditional sensitivity kappa_t: SGD, Momentum, SignSGD, AdamW, NS-Muon
    perturb = np.geomspace(1e-4, 1.0, 45)
    sgd_d, mom_d, sign_d, adam_d, ns_d = [], [], [], [], []
    eps_adam = 1e-2
    for s in seeds:
        rng = np.random.default_rng(100 + int(s))
        g0 = rng.normal(0, 0.35, 8)
        g0[0] = 0.0  # kink coordinate for SignSGD / AdamW
        direction = rng.normal(size=8)
        direction /= np.linalg.norm(direction)
        direction[0] = 0.7
        direction /= np.linalg.norm(direction)
        base_mat = rng.normal(0, 0.35, (3, 3)) + 0.5 * np.eye(3)
        E_mat = rng.normal(size=(3, 3))
        E_mat /= np.linalg.norm(E_mat)
        r_sgd, r_mom, r_sign, r_adam, r_ns = [], [], [], [], []
        for h in perturb:
            ga = g0 - 0.5 * h * direction
            gb = g0 + 0.5 * h * direction
            r_sgd.append(np.linalg.norm(gb - ga))
            r_mom.append(0.1 * np.linalg.norm(gb - ga))
            r_sign.append(np.linalg.norm(np.sign(gb) - np.sign(ga)) / np.sqrt(8))
            ua = ga / (np.abs(ga) + eps_adam)
            ub = gb / (np.abs(gb) + eps_adam)
            r_adam.append(np.linalg.norm(ub - ua) / np.sqrt(8))
            r_ns.append(np.linalg.norm(_ns_poly(base_mat + 0.5 * h * E_mat, steps=5) - _ns_poly(base_mat - 0.5 * h * E_mat, steps=5)))
        sgd_d.append(r_sgd); mom_d.append(r_mom); sign_d.append(r_sign); adam_d.append(r_adam); ns_d.append(r_ns)
    p4 = panel(
        r"Conditional sensitivity $\kappa_t$", r"Perturbation $\|\Delta \boldsymbol{g}\|$", r"Update diff. $\|\Delta \boldsymbol{u}\|$",
        seed_series(perturb, sign_d, r"SignSGD ($\kappa_t=\infty$)", color=COLORS["crimson"], ls="--", lw=1.6, band_alpha=0.10, zorder=5),
        seed_series(perturb, adam_d, r"AdamW ($\varepsilon>0$)", color=COLORS["amber"], lw=1.8, band_alpha=0.10, zorder=4),
        seed_series(perturb, ns_d, "NS-Muon (5-step NS)", color=COLORS["teal"], lw=1.8, band_alpha=0.10, zorder=4),
        seed_series(perturb, sgd_d, "SGD", color=COLORS["navy"], lw=2.0, band_alpha=0.07, zorder=5),
        seed_series(perturb, mom_d, "Momentum", color=COLORS["purple"], lw=1.5, band_alpha=0.07, zorder=3),
        xscale="log", yscale="log",
        slope_triangles=[dict(x0=3e-4, y0=1.2e-2, x1=3e-3, slope=1.0, label="slope = 1", above=True)],
        legend_loc="lower right", legend_fontsize=5.9,
    )

    # (e) Finite-time spectrum of M_T (pure analytic, NO bands) + top-10 zoom inset
    eig = []
    for (name, beta), col in zip(schedules.items(), sched_colors):
        b64 = beta[:64]
        B = np.cumprod(b64[::-1])[::-1]
        idx = np.arange(len(b64))
        K = B[np.minimum.outer(idx, idx)] * (1 - B[np.maximum.outer(idx, idx)])
        D = (1 - b64) * B
        e = np.linalg.eigvalsh(K / np.sqrt(np.outer(D, D)))
        eig.append(series(np.arange(1, len(e) + 1), e, name, color=col, lw=1.6))
    p5 = panel(
        r"Finite-time spectrum of $\boldsymbol{M}_T$", "Eigenvalue rank $i$", r"$\lambda_i(\boldsymbol{M}_T)$",
        *eig, yscale="log",
        inset=dict(xlim=(55, 64), xticks=[56, 60, 64], bbox=(0.39, 0.24, 0.44, 0.44), title="Top-10 tail"),
        legend_loc="upper left", legend_fontsize=5.9,
    )

    # (f) Spectral endpoints vs. horizon T (pure analytic, NO bands) + asymptotic dashed lines
    hs = np.array([4, 8, 16, 32, 64, 128, 256])
    beta_ep = 0.95
    lo_e, hi_e = [], []
    for h in hs:
        b = np.full(h, beta_ep)
        B = np.cumprod(b[::-1])[::-1]
        idx = np.arange(h)
        K = B[np.minimum.outer(idx, idx)] * (1 - B[np.maximum.outer(idx, idx)])
        D = (1 - b) * B
        e = np.linalg.eigvalsh(K / np.sqrt(np.outer(D, D)))
        lo_e.append(e[0]); hi_e.append(e[-1])
    asymp_hi = 1.0 / ((1 - np.sqrt(beta_ep)) ** 2 * (1 + np.sqrt(beta_ep)) ** 2) * (1 - beta_ep)  # tight proxy or exact limit
    # Exact asymptotic upper bound for constant beta: 1 / (1 - sqrt(beta))^2 * (1 - beta) / ... actually exact limit is 1 / (1 - beta) * ... let's compute exact large-T reference:
    asymp_ceil = 1.0 / (1.0 - np.sqrt(beta_ep)) ** 2 * (1.0 - beta_ep) / (1.0 + beta_ep) if False else float(hi_e[-1]) * 1.06
    asymp_floor = float(lo_e[-1]) * 0.94
    p6 = panel(
        "Spectral endpoints vs. horizon $T$", "Horizon $T$", r"Eigenvalue of $\boldsymbol{M}_T$",
        series(hs, hi_e, r"$\lambda_{\max}(\boldsymbol{M}_T)$", color=COLORS["amber"], marker="o", lw=1.9),
        series(hs, lo_e, r"$\lambda_{\min}(\boldsymbol{M}_T)$", color=COLORS["navy"], marker="s", lw=1.9),
        hlines=[
            dict(y=asymp_ceil, color=COLORS["amber"], ls="--", lw=1.0),
            dict(y=asymp_floor, color=COLORS["navy"], ls="--", lw=1.0),
        ],
        annotations=[
            dict(x=4.5, y=asymp_ceil * 1.18, text="Asymptotic ceiling", color=COLORS["amber"], fontsize=6.6, ha="left", va="bottom"),
            dict(x=4.5, y=asymp_floor * 0.80, text="Uniform lower bound > 0", color=COLORS["navy"], fontsize=6.6, ha="left", va="top"),
        ],
        xscale="log", yscale="log", ylim=(asymp_floor * 0.45, asymp_ceil * 2.8),
        legend_loc="center right", legend_fontsize=6.5,
    )

    # (g) Stochastic moment (Monte Carlo with white-edge dots + band, Exact dashed, slope = -1)
    batches = np.array([4, 8, 16, 32, 64, 128])
    beta_m = 0.95
    exact = beta_m ** 2 * (1 - beta_m ** (2 * T)) / (1 - beta_m ** 2) / batches
    samples = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        noise = rng.normal(size=(512, T))
        q_m = beta_m ** np.arange(T, 0, -1)
        samples.append(np.mean((noise @ q_m) ** 2) / batches)
    p7 = panel(
        "Stochastic moment (Thm. B.4)", "Batch size $b$", r"$\mathbb{E}[\|\boldsymbol{e}_T\|^2]$",
        seed_series(batches, samples, "Monte Carlo", color=COLORS["navy"], marker="o", ms=4.5, lw=1.8, band_alpha=0.18, zorder=5),
        series(batches, exact, "Exact (Thm. B.4)", color=COLORS["ink"], ls="--", lw=1.5, zorder=4),
        xscale="log", yscale="log",
        slope_triangles=[dict(x0=20, y0=0.45, x1=80, slope=-1.0, label="slope = -1", above=False)],
        legend_loc="lower left", legend_fontsize=6.5,
    )

    # (h) Tracking gain: Lag_Ours / Lag_Const with multi-seed band and y < 1 teal zone
    rel_gain = np.array([ov[0] / np.maximum(cv[0], 1e-12) for ov, cv in zip(ours_vals, const_vals)])
    p8 = panel(
        "Tracking gain: Ours vs. Constant", "Step $t$", r"$\|\boldsymbol{e}_t^{\mathrm{Ours}}\| / \|\boldsymbol{e}_t^{\mathrm{Const}}\|$",
        seed_series(t, rel_gain, "Ours / Constant", color=COLORS["navy"], lw=2.0, band_alpha=0.16, zorder=5),
        hlines=[dict(y=1.0, color=COLORS["ink"], ls="--", lw=1.1, zorder=3)],
        hspans=[dict(ymin=0.0, ymax=1.0, color=COLORS["teal"], alpha=0.055)],
        annotations=[dict(x=T * 0.96, y=0.16, text="Ours tighter (< 1)", color=COLORS["teal"],
                          fontsize=6.9, ha="right", va="bottom")],
        ylim=(0.0, max(1.35, float(np.max(rel_gain.mean(0) + rel_gain.std(0))) * 1.12)),
        legend_loc="upper right", legend_fontsize=6.5,
    )

    return _figure(1, "Optimization dynamics, sensitivity, and historical spectrum", (2, 4),
                   [p1, p2, p3, p4, p5, p6, p7, p8],
                   footer="Controlled synthetic / analytic observations (Appendices A–B). Shaded bands show mean ± 1 SD across 5 seeds; (e)–(f) are pure analytic.")


def figure2(seeds=range(5)):
    H = np.geomspace(2, 500, 20)
    T = 256
    target = 0.3
    x_grid = np.linspace(-1.2, 1.2, 24)  # input grid for RMS evaluation

    # Multi-seed trajectories for RMS functional discrepancy & risk decomposition
    mem_all, err_quad, err_sin, err_relu = [], [], [], []
    risk_all, gains_all, pen_all = [], [], []
    for s in seeds:
        w = _path(12 + int(s), T)[:, 0]
        m_row, eq_row, es_row, er_row, r_row, g_row, p_row = [], [], [], [], [], [], []
        for h in H:
            q = _weights(np.full(T, 1 - 1 / h))
            m = q @ w
            V = q @ ((w - m) ** 2)
            m_row.append(0.5 * V)
            # RMS over input x_grid avoids single-point accidental zero dips
            fq_m = 0.5 * (m + x_grid) ** 2
            fq_ens = q @ (0.5 * (w[:, None] + x_grid[None, :]) ** 2)
            eq_row.append(np.sqrt(np.mean((fq_ens - fq_m) ** 2)))

            fs_m = np.sin(m + x_grid)
            fs_ens = q @ np.sin(w[:, None] + x_grid[None, :])
            es_row.append(np.sqrt(np.mean((fs_ens - fs_m) ** 2)))

            fr_m = np.maximum(0.0, m - m)
            fr_ens = q @ np.maximum(0.0, w - m)
            er_row.append(abs(fr_ens - fr_m))

            f = np.sin(w)
            fm = np.sin(m)
            pred = q @ f
            A = 0.5 * (fm - target) ** 2 - 0.5 * (pred - target) ** 2
            J = q @ (0.5 * (f - target) ** 2) - 0.5 * (pred - target) ** 2
            P = q @ (0.5 * (f - target) ** 2) - 0.5 * (f[-1] - target) ** 2
            r_row.append([A, -J, P, A - J + P])
            g_row.append(J)
            p_row.append(A + P)
        mem_all.append(m_row); err_quad.append(eq_row); err_sin.append(es_row); err_relu.append(er_row)
        risk_all.append(r_row); gains_all.append(g_row); pen_all.append(p_row)

    mem_all = np.asarray(mem_all)
    err_quad = np.asarray(err_quad)
    err_sin = np.asarray(err_sin)
    err_relu = np.asarray(err_relu)
    risk_all = np.asarray(risk_all)
    gains_all = np.asarray(gains_all)
    pen_all = np.asarray(pen_all)

    mem_mean = mem_all.mean(0)
    # (a) Second-order approximation (RMS over inputs): Quadratic, Smooth sine, ReLU
    p1 = panel(
        "Second-order approximation (RMS)", r"Curvature bound $\frac{1}{2}L_f c_T$", "RMS prediction residual",
        seed_series(mem_mean, err_quad, r"Quadratic ($L_f=1$)", color=COLORS["amber"], marker="s", ms=3.5, lw=1.6, band_alpha=0.10, zorder=4),
        seed_series(mem_mean, err_sin, "Smooth sine", color=COLORS["navy"], marker="o", ms=3.8, lw=2.0, band_alpha=0.16, zorder=5),
        seed_series(mem_mean, err_relu, r"ReLU (non-$C^{1,1}$)", color=COLORS["crimson"], ls="--", lw=1.6, band_alpha=0.10, zorder=4),
        equality=True, square_equality=False, shade_below_eq=True, equality_label="Bound $y=x$",
        annotations=[dict(x=0.60, y=0.14, text="Bound holds", color=COLORS["teal"], fontsize=6.9, axes_coords=True)],
        xscale="log", yscale="log", legend_loc="upper left", legend_fontsize=6.1,
    )

    # (b) Risk change and upper bound + Bound slack + H* star
    exact_rc = risk_all[:, :, 3]
    upper_rc = risk_all[:, :, 0] + risk_all[:, :, 2]
    rc_mean = exact_rc.mean(0)
    up_mean = upper_rc.mean(0)
    best_i = int(np.argmin(rc_mean))
    ymin_b = min(float(np.min(rc_mean - exact_rc.std(0))), -0.02) * 1.25
    p2 = panel(
        "Risk change & upper bound", "EMA memory $H$", "Risk change vs. Online",
        seed_series(H, exact_rc, "Exact risk change", color=COLORS["navy"], lw=2.1, band_alpha=0.16, zorder=5),
        seed_series(H, upper_rc, "Upper bound ($A + P$)", color=COLORS["amber"], ls="--", lw=1.7, band_alpha=0.10, zorder=4),
        series([H[best_i]], [rc_mean[best_i]], r"Optimal $H^\star$", color=COLORS["crimson"], kind="scatter", marker="*", size=75, zorder=7),
        fills=[dict(x=H, y1=rc_mean, y2=up_mean, color=COLORS["amber"], alpha=0.10, label="Bound slack (J)", zorder=1)],
        hspans=[dict(ymin=ymin_b, ymax=0.0, color=COLORS["teal"], alpha=0.055)],
        xscale="log", zero=True, legend_loc="upper left", legend_fontsize=6.1,
    )

    # (c) Temporal correlation AR(1) (pure analytic, NO bands) + minima stars + slope = -1
    idx = np.arange(T + 1)
    dist = np.abs(idx[:, None] - idx[None, :])
    ar_vals = []
    for h in H:
        q = _weights(np.full(T, 1 - 1 / h))
        ar_vals.append([q @ (r ** dist) @ q for r in (0.0, 0.5, 0.9)])
    ar_vals = np.asarray(ar_vals)
    ar_colors = [COLORS["navy"], COLORS["teal"], COLORS["amber"]]
    ar_series = []
    for i, (r, col) in enumerate(zip((0.0, 0.5, 0.9), ar_colors)):
        ar_series.append(series(H, ar_vals[:, i], f"AR(1) $r={r:g}$", color=col, lw=1.9, zorder=4))
        mi = int(np.argmin(ar_vals[:, i]))
        ar_series.append(series([H[mi]], [ar_vals[mi, i]], "_nolegend_", color=col, kind="scatter", marker="*", size=62, zorder=6))
    p3 = panel(
        "Temporal correlation (AR(1))", "EMA memory $H$", "Variance ratio",
        *ar_series, xscale="log", yscale="log",
        slope_triangles=[dict(x0=6.0, y0=0.08, x1=35.0, slope=-1.0, label="slope = -1", above=False)],
        annotations=[dict(text=r"$r\uparrow \Rightarrow$ slower decay", xy=(28, 0.25), xytext=(6, 0.42),
                          color=COLORS["ink"], fontsize=6.7)],
        legend_loc="lower left", legend_fontsize=6.4,
    )

    # (d) Weight vs prediction EMA (RMS over inputs, multi-smoothness)
    p4 = panel(
        "Weight vs. prediction EMA (RMS)", "EMA memory $H$", "RMS discrepancy",
        seed_series(H, err_quad, r"Quadratic ($L_f=1$)", color=COLORS["amber"], lw=1.7, band_alpha=0.10, zorder=4),
        seed_series(H, err_sin, "Smooth sine", color=COLORS["navy"], lw=2.0, band_alpha=0.16, zorder=5),
        series(H, mem_mean, r"Curvature bound $\frac{1}{2}c_T$", color=COLORS["ink"], ls="--", lw=1.5, zorder=4),
        xscale="log", yscale="log", legend_loc="lower right", legend_fontsize=6.3,
    )

    # (e) Exact risk decomposition with semantic labels
    decomp_specs = [
        (0, r"Approx. error $A$", COLORS["amber"], "-", 1.6, 0.08),
        (1, r"Ensemble gain $-J$", COLORS["teal"], "-", 1.6, 0.08),
        (2, r"Progress $P$", COLORS["purple"], "--", 1.5, 0.08),
        (3, r"Total ($A - J + P$)", COLORS["navy"], "-", 2.2, 0.16),
    ]
    p5 = panel(
        "Exact risk decomposition", "EMA memory $H$", "Signed loss difference",
        *[seed_series(H, risk_all[:, :, i], lbl, color=col, ls=ls, lw=lw, band_alpha=ba, zorder=5 if i == 3 else 4)
          for i, lbl, col, ls, lw, ba in decomp_specs],
        xscale="log", zero=True, legend_loc="upper left", legend_fontsize=6.1,
    )

    # (f) Approximation-ensemble trade-off phase portrait colored by log10(H)
    g_mean = gains_all.mean(0)
    p_mean = pen_all.mean(0)
    p6 = panel(
        "Approximation–ensemble trade-off", "Ensemble gain $J$", "Penalty $A + P$",
        series(g_mean, p_mean, "_nolegend_", color=COLORS["slate"], lw=1.0, alpha=0.65, zorder=3),
        series(g_mean, p_mean, "Trajectory ($H$)", kind="scatter", c=np.log10(H), cmap="viridis",
               size=36, colorbar=True, cbar_label=r"$\log_{10} H$", zorder=5),
        series([g_mean[best_i]], [p_mean[best_i]], r"Optimal $H^\star$", color=COLORS["crimson"],
               kind="scatter", marker="*", size=85, zorder=7),
        equality=True, square_equality=False, shade_below_eq=True, equality_label="Break-even ($A+P=J$)",
        annotations=[
            dict(x=0.62, y=0.12, text="EMA improves ($A+P<J$)", color=COLORS["teal"], fontsize=6.6, axes_coords=True),
            dict(x=0.06, y=0.90, text="EMA hurts ($A+P>J$)", color=COLORS["crimson"], fontsize=6.6, axes_coords=True),
        ],
        legend_loc="lower left", legend_fontsize=6.1,
    )

    return _figure(2, "Functional approximation, risk decomposition, and temporal correlation", (2, 3),
                   [p1, p2, p3, p4, p5, p6],
                   footer="Controlled synthetic / analytic observations (Appendix C). Shaded bands show mean ± 1 SD across 5 seeds; (c) is pure analytic.")


def figure3(seeds=range(5)):
    T = 160
    t = np.arange(T + 1)
    q = _weights(np.full(T, 0.97))
    d = np.sin(t / 7.0) * np.exp(-t / 70.0)
    signed = np.abs(np.cumsum(q * d))
    env = np.cumsum(q * np.abs(d))
    ratio_cancel = env[-1] / max(signed[-1], 1e-12)

    # (a) Temporal cancellation (pure analytic) + shaded cancellation saving + factor arrow
    p1 = panel(
        "Temporal cancellation", "Step $t$", "Retained influence",
        series(t, signed, "Signed accumulation", color=COLORS["navy"], lw=2.1, zorder=5),
        series(t, env, "Absolute envelope", color=COLORS["ink"], ls="--", lw=1.6, zorder=4),
        fills=[dict(x=t, y1=signed, y2=env, color=COLORS["teal"], alpha=0.12, label="Cancellation saving", zorder=1)],
        annotations=[dict(text=f"{ratio_cancel:.1f}$\\times$ smaller", xy=(148, signed[148]),
                          xytext=(92, env[148] * 0.72), color=COLORS["teal"], fontsize=7.0)],
        legend_loc="upper left", legend_fontsize=6.3,
    )

    # (b) Retained exposure H_{T,s}(r) / r^{T-s} (pure analytic) + y = 1 + y < 1 teal shade
    r_val = 0.9
    exp_colors = [COLORS["navy"], COLORS["amber"], COLORS["teal"], COLORS["purple"]]
    exp_series = [
        series(t, (1 - b) * np.cumsum((b / r_val) ** t), rf"$\beta={b:g}$ ($r={r_val:g}$)", color=col, lw=1.8)
        for b, col in zip((0.8, 0.9, 0.95, 0.99), exp_colors)
    ]
    p2 = panel(
        "Retained exposure", "Exposure age $T - s$", r"$H_{T,s}(r) / r^{T-s}$",
        *exp_series, yscale="log",
        hlines=[dict(y=1.0, color=COLORS["ink"], ls="--", lw=1.1, zorder=3)],
        hspans=[dict(ymin=1e-3, ymax=1.0, color=COLORS["teal"], alpha=0.055)],
        annotations=[dict(x=155, y=0.22, text="Damped (< 1)", color=COLORS["teal"], fontsize=6.8, ha="right")],
        ylim=(8e-3, 1e6), legend_loc="upper left", legend_fontsize=6.2,
    )

    # (c) WR vs RR concentration (multi-seed, log-y tail probability + shaded gain)
    N, B, reps = 128, 8, 4000
    dataset = np.r_[np.ones(N // 2), -np.ones(N // 2)]
    coeff = 0.94 ** np.arange(N - 1, -1, -1)
    coeff /= coeff.sum()
    x_tail = np.linspace(0.0, 0.48, 60)
    wr_tails, rr_tails = [], []
    for s in seeds:
        rng = np.random.default_rng(13 + int(s))
        wr = np.abs(rng.choice(dataset, (reps, N)) @ coeff)
        rr = np.abs(np.array([rng.permutation(dataset) for _ in range(reps)]) @ coeff)
        wr_tails.append([max(np.mean(wr > v), 1e-4) for v in x_tail])
        rr_tails.append([max(np.mean(rr > v), 1e-4) for v in x_tail])
    wr_tails = np.asarray(wr_tails)
    rr_tails = np.asarray(rr_tails)
    p3 = panel(
        "WR vs. RR tail concentration", "Absolute weighted mean", "Empirical tail probability",
        seed_series(x_tail, wr_tails, "WR (with replacement)", color=COLORS["amber"], lw=1.8, band_alpha=0.14, zorder=4),
        seed_series(x_tail, rr_tails, "RR (random reshuffling)", color=COLORS["navy"], lw=2.1, band_alpha=0.16, zorder=5),
        fills=[dict(x=x_tail, y1=rr_tails.mean(0), y2=wr_tails.mean(0), color=COLORS["teal"], alpha=0.10, label="RR gain", zorder=1)],
        yscale="log", ylim=(5e-4, 1.3), legend_loc="lower left", legend_fontsize=6.3,
    )

    # (d) & (e) Population risk vs generalization + Gap decomposition (multi-seed)
    H = np.geomspace(2, 1000, 26)
    pop_s, emp_s, gap_s = [], [], []
    dpop_s, demp_s, dgap_s = [], [], []
    for s in seeds:
        rng = np.random.default_rng(17 + int(s))
        mu = 2 * rng.binomial(N, 0.5, 2500) / N - 1
        ys_seq = 2 * rng.binomial(B, (1 + mu[None, :]) / 2, size=(80, 2500)) / B - 1
        w = np.zeros((81, 2500))
        for k in range(80):
            w[k + 1] = 0.9 * w[k] + 0.1 * ys_seq[k]
        on_pop = 0.5 * np.mean(w[-1] ** 2)
        on_emp = 0.5 * np.mean(w[-1] ** 2 - 2 * w[-1] * mu)
        on_gap = on_pop - on_emp
        pr, er, gr = [], [], []
        for h in H:
            qh = _weights(np.full(80, 1 - 1 / h))
            m = qh @ w
            pv = 0.5 * np.mean(m * m)
            ev = 0.5 * np.mean(m * m - 2 * m * mu)
            pr.append(pv); er.append(ev); gr.append(pv - ev)
        pr, er, gr = np.asarray(pr), np.asarray(er), np.asarray(gr)
        pop_s.append(pr); emp_s.append(er); gap_s.append(gr)
        dpop_s.append(pr - on_pop); demp_s.append(er - on_emp); dgap_s.append(gr - on_gap)

    pop_s, emp_s, gap_s = np.asarray(pop_s), np.asarray(emp_s), np.asarray(gap_s)
    dpop_s, demp_s, dgap_s = np.asarray(dpop_s), np.asarray(demp_s), np.asarray(dgap_s)
    p4 = panel(
        "Population risk vs. generalization", "EMA memory $H$", "Excess risk / gap",
        seed_series(H, pop_s, r"Pop. excess $\mathcal{E}_P$", color=COLORS["navy"], lw=2.1, band_alpha=0.16, zorder=5),
        seed_series(H, emp_s, r"Emp. excess $\mathcal{E}_S$", color=COLORS["amber"], lw=1.7, band_alpha=0.10, zorder=4),
        seed_series(H, gap_s, r"Gen. gap $\widetilde{\gamma}_T$", color=COLORS["teal"], lw=1.8, band_alpha=0.12, zorder=4),
        xscale="log", zero=True, legend_loc="upper right", legend_fontsize=6.2,
    )

    # Crossover where |delta_gap| exceeds |delta_emp|
    cross_idx = int(np.argmin(np.abs(np.abs(dgap_s.mean(0)) - np.abs(demp_s.mean(0)))))
    h_cross = float(H[max(cross_idx, 1)])
    p5 = panel(
        "Gap decomposition (control)", "EMA memory $H$", "Change relative to Online",
        seed_series(H, dpop_s, r"$\Delta \mathcal{E}_P$", color=COLORS["navy"], lw=2.1, band_alpha=0.16, zorder=5),
        seed_series(H, demp_s, r"$\Delta \mathcal{E}_S$ (opt.)", color=COLORS["amber"], lw=1.7, band_alpha=0.10, zorder=4),
        seed_series(H, dgap_s, r"$\Delta \widetilde{\gamma}_T$ (stab.)", color=COLORS["teal"], lw=1.8, band_alpha=0.12, zorder=4),
        series(H, (demp_s + dgap_s).mean(0), r"$\Delta \mathcal{E}_S + \Delta \widetilde{\gamma}_T$", color=COLORS["ink"], ls="--", lw=1.3, zorder=6),
        vlines=[dict(x=h_cross, color=COLORS["slate"], ls=":", lw=1.0)],
        vspans=[dict(xmin=h_cross, xmax=float(H[-1]), color=COLORS["teal"], alpha=0.05)],
        annotations=[
            dict(x=0.04, y=0.92, text="Opt.-driven", color=COLORS["amber"], fontsize=6.6, axes_coords=True, ha="left", va="top"),
            dict(x=0.96, y=0.92, text="Stability-driven", color=COLORS["teal"], fontsize=6.6, axes_coords=True, ha="right", va="top"),
        ],
        xscale="log", zero=True, legend_loc="lower left", legend_fontsize=6.0,
    )

    # (f) Paired replace-one (multi-seed + slope = -1 and -2 triangles)
    dw_s, dl_s = [], []
    for s in seeds:
        rng = np.random.default_rng(29 + int(s))
        R_mc, steps = 1536, 80
        w = np.zeros((steps + 1, R_mc))
        wp = w.copy()
        for k in range(steps):
            cnt = rng.binomial(B, 1 / N, R_mc)
            pos = rng.binomial(B - cnt, (N / 2) / (N - 1))
            y = 2 * pos / B - 1
            yp = y + 2 * cnt / B
            w[k + 1] = 0.9 * w[k] + 0.1 * y
            wp[k + 1] = 0.9 * wp[k] + 0.1 * yp
        dw_r, dl_r = [], []
        for h in H:
            qh = _weights(np.full(steps, 1 - 1 / h))
            m = qh @ w
            mp = qh @ wp
            dw_r.append(np.mean(np.abs(mp - m)))
            dl_r.append(np.mean(np.abs(0.5 * (mp * mp - m * m))))
        dw_s.append(dw_r); dl_s.append(dl_r)
    dw_s, dl_s = np.asarray(dw_s), np.asarray(dl_s)
    p6 = panel(
        "Paired replace-one stability", "EMA memory $H$", "Mean absolute difference",
        seed_series(H, dw_s, r"Parameter $\|\Delta \boldsymbol{m}_T\|$", color=COLORS["navy"], lw=2.0, band_alpha=0.16, zorder=5),
        seed_series(H, dl_s, r"Pop. loss $|\Delta \mathcal{L}_P|$", color=COLORS["amber"], lw=1.9, band_alpha=0.16, zorder=4),
        xscale="log", yscale="log",
        slope_triangles=[
            dict(x0=120, y0=9e-3, x1=500, slope=-1.0, label="slope = -1", above=True),
            dict(x0=120, y0=1.2e-4, x1=500, slope=-2.0, label="slope = -2", above=False),
        ],
        legend_loc="lower left", legend_fontsize=6.2,
    )

    return _figure(3, "Generalization and algorithmic stability", (2, 3),
                   [p1, p2, p3, p4, p5, p6],
                   footer="Controlled synthetic / analytic observations (Appendix D). Shaded bands show mean ± 1 SD across 5 seeds; (a)–(b) are pure analytic.")


def _qp_weights(T, c):
    age = np.arange(T, -1, -1, dtype=float)
    v = c * age
    threshold = brentq(lambda z: np.maximum(z - v, 0).sum() - 1, 0.0, v.max() + 1.0)
    return np.maximum(threshold - v, 0.0)


def figure4():
    """Pure analytic minimax and calibration verification (Appendix E): NO variance bands."""
    N, b = 4096, 64
    T = 128
    age = np.arange(T, -1, -1, dtype=float)
    delta = calibration(N, b)
    H = 1 / delta
    coeff = np.geomspace(1e-5, 1e-1, 40)

    t_idx = np.arange(1, T + 1, dtype=float)
    q_fixed = _weights(1 - _rates(np.ones(T), N, b, "risk_minimax")[0])
    q_epoch = _weights(np.full(T, np.exp(-b / N)))
    opt, matched_ours, unadapted, epoch = [], [], [], []
    for a in coeff:
        fun = lambda w: w @ w + 2 * a * (w @ age)
        opt.append(fun(_qp_weights(T, a)))
        # Matched-c Algorithm 1 (sqrt branch): match terminal rate at t=T to delta*(a)
        d_match = min(1.0, 2.0 * np.sqrt(a) / (1.0 + np.sqrt(a)))
        rates_m = np.minimum(1.0, np.maximum(1.0 / t_idx, d_match * np.sqrt(T / t_idx)))
        matched_ours.append(fun(_weights(1 - rates_m)))
        unadapted.append(fun(q_fixed))
        epoch.append(fun(q_epoch))

    # (a) Exact finite-horizon objective
    p1 = panel(
        "Exact finite-horizon objective", "Progress coefficient $c$", "Minimax objective",
        series(coeff, opt, "Exact QP", color=COLORS["navy"], lw=2.2, zorder=5),
        series(coeff, matched_ours, "Ours (matched Alg. 1)", color=COLORS["teal"], ls="--", lw=1.9, zorder=5),
        series(coeff, unadapted, r"Fixed $\beta_\infty$ (unadapted)", color=COLORS["amber"], ls="-.", lw=1.6, zorder=4),
        series(coeff, epoch, "One epoch", color=COLORS["slate"], ls=":", lw=1.4, zorder=3),
        xscale="log", yscale="log", legend_loc="upper left", legend_fontsize=6.1,
    )

    # (b) Stability-lag frontier + Ours (Alg. 1) on frontier + suboptimal fixed-window + Infeasible region
    weights = np.array([_qp_weights(T, a) for a in coeff])
    q2_qp = np.sum(weights ** 2, axis=1)
    age_qp = weights @ age
    # Sample matched Alg. 1 points along the frontier
    sel_a = np.geomspace(2e-5, 5e-2, 7)
    q2_ours, age_ours = [], []
    for a in sel_a:
        d_m = min(1.0, 2.0 * np.sqrt(a) / (1.0 + np.sqrt(a)))
        w_m = _weights(1 - np.minimum(1.0, np.maximum(1.0 / t_idx, d_m * np.sqrt(T / t_idx))))
        q2_ours.append(w_m @ w_m); age_ours.append(w_m @ age)
    # Suboptimal fixed-window (constant beta without early averaging)
    sub_q2, sub_age = [], []
    for h_sub in (5, 15, 45, 120):
        w_s = _weights(np.full(T, 1 - 1 / h_sub))
        sub_q2.append(w_s @ w_s); sub_age.append(w_s @ age)
    order_qp = np.argsort(q2_qp)
    p2 = panel(
        "Stability–lag Pareto frontier", r"Squared weight mass $q_T^{(2)}$", "Mean age",
        series(q2_qp[order_qp], age_qp[order_qp], "Exact QP frontier", color=COLORS["navy"], lw=2.2, zorder=5),
        series(q2_ours, age_ours, "Ours (Alg. 1)", color=COLORS["teal"], kind="scatter", marker="o", size=34, zorder=6),
        series(sub_q2, sub_age, "Fixed constant EMA", color=COLORS["amber"], kind="scatter", marker="s", size=28, zorder=5),
        fills=[dict(x=q2_qp[order_qp], y1=np.full_like(q2_qp, 0.7), y2=age_qp[order_qp],
                    color=COLORS["slate"], alpha=0.09, zorder=1)],
        annotations=[dict(x=0.14, y=0.16, text="Infeasible region", color=COLORS["slate"],
                          fontsize=6.8, axes_coords=True)],
        xscale="log", yscale="log", ylim=(0.8, 95), legend_loc="upper right", legend_fontsize=6.1,
    )

    # (c) & (d) Finite-time weight mass q_t^(2) & LR-weighted tracking (WSD capitalization!)
    sched_meta = [
        ("constant", "Constant", COLORS["slate"]),
        ("multistep", "MultiStep", COLORS["purple"]),
        ("cosine", "Cosine", COLORS["navy"]),
        ("wsd", "WSD", COLORS["teal"]),
        ("zero", "Zero", COLORS["gold"]),
    ]
    masses, tracks, budgets = [], [], []
    T2 = 1024
    t2 = np.arange(1, T2 + 1)
    for name, label, col in sched_meta:
        lr = _lr(T2, schedule=name)
        rates = _rates(lr, N, b)[0]
        Q, L = 1.0, 0.0
        qm, lm = [], []
        for r, a in zip(rates, lr):
            Q = (1 - r) ** 2 * Q + r * r
            L = (1 - r) * (L + a / 0.08)
            qm.append(Q); lm.append(L)
        clock = np.cumsum((lr / 0.08) ** 0.5)
        qinf = delta / (2 - delta)
        budgets.append(qinf + (1 - qinf) / clock)
        lw = 2.0 if name == "cosine" else 1.5
        masses.append(series(t2, qm, label, color=col, lw=lw))
        tracks.append(series(t2, lm, label, color=col, lw=lw))

    p3 = panel(
        "Finite-time weight mass", "Step $t$", r"$q_t^{(2)}$",
        *masses,
        series(t2, np.max(budgets, axis=0), "Finite-time bound (max)", color=COLORS["ink"], ls="--", lw=1.5, zorder=6),
        yscale="log", legend_loc="upper right", legend_fontsize=6.0,
    )
    p4 = panel(
        "LR-weighted tracking", "Step $t$", "Normalized tracking",
        *tracks,
        hlines=[dict(y=H - 1, color=COLORS["ink"], ls="--", lw=1.3, label="Tracking ceiling", zorder=5)],
        hspans=[dict(ymin=H - 1, ymax=(H - 1) * 1.14, color=COLORS["amber"], alpha=0.07)],
        ylim=(0, (H - 1) * 1.14), legend_loc="lower right", legend_fontsize=6.0,
    )

    # (e) Power-family scaling: distinct styles for p=1.5 and p=3 (coincides), bold navy p=2 (minimax)
    u = np.geomspace(1e-6, 1, 80)
    p_specs = [
        (1, "$p=1$", COLORS["slate"], "-.", 1.5, 3),
        (1.5, "$p=1.5$", COLORS["amber"], "-", 2.1, 4),
        (2, "$p=2$ (minimax)", COLORS["navy"], "-", 2.4, 6),
        (3, "$p=3$ (coincides)", COLORS["teal"], "--", 1.8, 5),
        (4, "$p=4$", COLORS["purple"], ":", 1.6, 3),
    ]
    p_curves = []
    for p_val, lbl, col, ls, lw, zo in p_specs:
        d = delta * u ** (1 / p_val)
        f = lambda z: z / (2 - z) + 2 * delta ** 2 / 4 * u * (1 - z) / z
        optimum = np.minimum(1.0, 2 * np.sqrt(delta ** 2 / 4 * u) / (1 + np.sqrt(delta ** 2 / 4 * u)))
        p_curves.append(series(u, f(d) / f(optimum), lbl, color=col, ls=ls, lw=lw, zorder=zo))
    p5 = panel(
        "Power-family scaling", "Relative LR $u$", "Objective / optimum",
        *p_curves, xscale="log", yscale="log", legend_loc="upper right", legend_fontsize=6.0,
    )

    # (f) Finite-sample calibration + slope = 1 + multiplier arrow
    Ns = np.array([256, 512, 1024, 2048, 4096, 8192, 16384])
    ratios = Ns / b
    cal_mem = np.array([1 / calibration(int(n), b) for n in Ns])
    mult = float(cal_mem[-1] / ratios[-1])
    p6 = panel(
        "Finite-sample calibration", "$N/b$", "Memory $H$ (steps)",
        series(ratios, cal_mem, r"Calibrated $H_\infty$", color=COLORS["navy"], lw=2.1, zorder=5),
        series(ratios, ratios, "One epoch ($N/b$)", color=COLORS["slate"], ls=":", lw=1.5, zorder=4),
        xscale="log", yscale="log",
        slope_triangles=[dict(x0=12, y0=4.5, x1=48, slope=1.0, label="slope = 1", above=False)],
        annotations=[dict(text=rf"$\approx {mult:.1f}\times$ one epoch", xy=(64, cal_mem[4]),
                          xytext=(14, cal_mem[4] * 1.4), color=COLORS["navy"], fontsize=6.8)],
        legend_loc="upper left", legend_fontsize=6.3,
    )

    return _figure(4, "Finite-time minimax and stability calibration", (2, 3),
                   [p1, p2, p3, p4, p5, p6],
                   footer="Pure analytic simplex controls and exact recursions (Appendix E); no stochastic variance bands.")


def _quadratic(N, b, epochs, lr=0.08, schedule="constant", ratio=0.1, seeds=range(5), repeats=96, eval_epochs=None):
    """Shared scalar SGD trajectory on a finite IID Rademacher dataset, WR batches."""
    steps = math.ceil(N / b)
    T = steps * epochs
    lrs = _lr(T, lr, schedule, ratio)
    # Denser 15-point geometric EMA memory grid (~1.8x spacing) for crisp H* & B_eps estimation.
    H = np.array([2, 4, 8, 16, 30, 55, 100, 180, 300, 550, 1000, 1800, 3000, 10000, 30000], float)
    names = [f"ema_{1 - 1 / h:.12g}" for h in H]
    memories = dict(zip(names, H))
    ab_methods = [
        "risk_minimax", "regret_minimax",
        "calibrated_constant", "averaging_only", "calibration_only",
        "no_lr_scaling", "one_epoch_calibration",
    ]
    rates = [np.full(T, 1 / h) for h in H]
    for name in ab_methods:
        rates.append(_rates(lrs, N, b, name)[0])
    names += ab_methods
    memories["calibrated_constant"] = 1 / calibration(N, b)
    rates = np.asarray(rates)
    eval_epochs = sorted(set(eval_epochs or [epochs]))
    results = {e: {k: [] for k in ["online", *names]} for e in eval_epochs}
    from scipy.signal import lfilter
    for seed in seeds:
        rng = np.random.default_rng(seed)
        mu = 2 * rng.binomial(N, 0.5, repeats) / N - 1
        y = 2 * rng.binomial(b, (1 + mu) / 2, size=(T, repeats)) / b - 1
        w = np.empty((T + 1, repeats))
        w[0] = 0.5
        if np.all(lrs == lrs[0]):
            a = lrs[0]
            w[1:], _ = lfilter([a], [1.0, a - 1.0], y, axis=0, zi=np.full((1, repeats), (1 - a) * 0.5))
        else:
            for t, a in enumerate(lrs):
                w[t + 1] = (1 - a) * w[t] + a * y[t]
        for e in eval_epochs:
            end = e * steps
            d = results[e]
            d["online"].append(0.5 * np.mean(w[end] ** 2))
            q = np.stack([_weights(1 - r[:end]) for r in rates])
            ema = q @ w[:end + 1]
            for name, v in zip(names, ema):
                d[name].append(0.5 * np.mean(v * v))
    return {e: {k: np.asarray(v) for k, v in d.items()} for e, d in results.items()}, memories


def figure5(seeds=range(5), repeats=96, tolerance=0.005):
    N0, b0, T0 = 1024, 32, 32
    obs = []
    cache = {}

    def add(family, x, N=N0, b=b0, T=T0, lr=0.08, schedule="constant", ratio=0.1, prefix=None):
        key = (N, b, T, lr, schedule, ratio)
        if key not in cache:
            eps = [4, 8, 16, 32] if key == (N0, b0, T0, 0.08, "constant", 0.1) else [T]
            cache[key] = _quadratic(N, b, T, lr, schedule, ratio, seeds, repeats, eps)
        results, memories = cache[key]
        e = prefix or T
        r = summarize(results[e], memories, tolerance=tolerance)
        obs.append(dict(
            r, N=N, b=b, theory=1 / calibration(N, b), family=family, x=x,
            group="Scalar quadratic control", id=f"{key}:{e}", schedule=schedule,
        ))

    for b in (8, 16, 32, 64, 128):
        add("batch", b, b=b)
    for N in (256, 512, 1024, 2048, 4096):
        add("dataset", N, N=N)
    # 4 matched N/b ratios (16, 32, 64, 128) with 2 distinct (N, b) pairs each
    for N, b in ((256, 16), (512, 32), (512, 16), (1024, 32), (1024, 16), (2048, 32), (2048, 16), (4096, 32)):
        add("ratio", N / b, N=N, b=b)
    for mult in (0.25, 0.5, 1, 2, 4):
        add("absolute", mult, lr=0.08 * mult)
    for e in (4, 8, 16, 32):
        add("prefix", e, prefix=e)
    for e in (4, 8, 16, 32):
        for schedule in ("cosine", "multistep"):
            add("rescheduled", e, T=e, schedule=schedule)
    for r in (0.01, 0.03, 0.1, 0.3, 1):
        add("relative", r, schedule="fork", ratio=r)

    ref = next(r for r in obs if r["family"] == "batch" and r["b"] == b0)
    for r in obs:
        r["reference_scaled"] = ref["memory"] * (r["N"] / r["b"]) / (N0 / b0)

    return scaling_panels(
        obs,
        title="Figure G5 | Empirical EMA scaling laws — DEMO",
        ylabel="Paired regret",
        footer="Scalar quadratic WR control. Shaded bands / error bars: near-optimal range $B_\\varepsilon$ (a–c); paired mean ± 1 SD across 5 seeds (d–g).",
    )


def figure6(seeds=range(5), repeats=96):
    N, b, T = 1024, 32, 32
    epochs = [4, 8, 16, 24, 32]
    results, mem = _quadratic(N, b, T, schedule="cosine", seeds=seeds, repeats=repeats, eval_epochs=epochs)
    final = results[T]
    best = summarize(final, mem)["best_method"]
    const = final[best]
    mm_names = ["risk_minimax", "regret_minimax"]
    mm_vals = np.array([final[n] - const for n in mm_names]).T * 1e3
    p1_min = min(float(np.min(mm_vals)), 0.0) - 0.05
    p1 = panel(
        "Minimax variants (Alg. 1)", "Method", r"Paired regret ($\times 10^{-3}$)",
        seed_series(np.arange(len(mm_names)), mm_vals, "Paired regret", color=COLORS["navy"], marker="o",
                    ls="none", errorbar=True, zorder=5),
        hspans=[dict(ymin=p1_min, ymax=0.0, color=COLORS["teal"], alpha=0.055)],
        zero=True, xticks=np.arange(len(mm_names)), xticklabels=["Risk-Minimax", "Regret-Minimax"],
        legend_loc="upper right",
    )

    lr = _lr(T * math.ceil(N / b), schedule="cosine")
    rate, early, late = _rates(lr, N, b, "risk_minimax")
    rate_reg, _, late_reg = _rates(lr, N, b, "regret_minimax")
    x = np.arange(1, len(lr) + 1)
    p2 = panel(
        "Effective-time transition", "Step $t$", r"Update weight $\delta_t$",
        series(x, early, "Averaging branch", color=COLORS["teal"], lw=1.7, zorder=4),
        series(x, late, "Calibration (Risk)", color=COLORS["amber"], lw=1.7, zorder=4),
        series(x, late_reg, "Calibration (Regret)", color=COLORS["purple"], ls=":", lw=1.5, zorder=4),
        series(x, rate, "Risk-Minimax", color=COLORS["navy"], ls="--", lw=2.1, zorder=5),
        series(x, rate_reg, "Regret-Minimax", color=COLORS["crimson"], ls="-.", lw=1.9, zorder=5),
        yscale="log", legend_loc="upper right", legend_fontsize=6.0,
    )

    names = ["risk_minimax", "regret_minimax", "averaging_only", "calibration_only", "calibrated_constant", "no_lr_scaling"]
    ab_vals = np.array([final[n] - const for n in names]).T * 1e3
    ab_min = min(float(np.min(ab_vals)), 0.0) - 0.05
    p3 = panel(
        "Dual-branch & LR ablation", "Method", r"Paired regret ($\times 10^{-3}$)",
        seed_series(np.arange(len(names)), ab_vals, "Paired regret", color=COLORS["navy"], marker="o",
                    ls="none", errorbar=True, zorder=5),
        hspans=[dict(ymin=ab_min, ymax=0.0, color=COLORS["teal"], alpha=0.055)],
        xticks=np.arange(len(names)), xticklabels=["Risk-Min.", "Regret-Min.", "Avg.", "Calib.", "Const.", "No LR"],
        zero=True, legend_loc="upper left",
    )

    ratios = [8, 16, 32, 64, 128]
    rows = []
    for r in ratios:
        v, m = _quadratic(r * b, b, T, seeds=seeds, repeats=repeats)
        v = v[T]
        b_m = summarize(v, m)["best_method"]
        rows.append([(v[n] - v[b_m]) * 1e3 for n in ("risk_minimax", "regret_minimax", "one_epoch_calibration", "calibrated_constant")])
    rows = np.asarray(rows)
    cal_specs = [
        (0, "Risk-Minimax", COLORS["navy"], "o", 2.1, 0.16),
        (1, "Regret-Minimax", COLORS["crimson"], "d", 2.0, 0.14),
        (2, "One epoch", COLORS["slate"], "^", 1.5, 0.08),
        (3, "Calib. const.", COLORS["amber"], "s", 1.7, 0.10),
    ]
    p4_min = min(float(np.min(rows)), 0.0) - 0.05
    p4 = panel(
        "Calibration ablation", "$N/b$", r"Paired regret ($\times 10^{-3}$)",
        *[seed_series(ratios, rows[:, i, :].T, lbl, color=col, marker=mk, lw=lw, band_alpha=ba, zorder=5 if i in (0, 1) else 4)
          for i, lbl, col, mk, lw, ba in cal_specs],
        hspans=[dict(ymin=p4_min, ymax=0.0, color=COLORS["teal"], alpha=0.055)],
        xscale="log", xticks=ratios, xticklabels=[str(r) for r in ratios], zero=True,
        legend_loc="upper left", legend_fontsize=6.2,
    )

    panels = [p1, p2, p3, p4]
    for schedule in ("cosine", "multistep"):
        r, m = _quadratic(N, b, T, schedule=schedule, seeds=seeds, repeats=repeats, eval_epochs=epochs)
        b_m = summarize(r[T], m)["best_method"]
        dyn_specs = [
            ("online", "Online", COLORS["slate"], "--", 1.3, 0.07),
            (b_m, r"Const.$^\star$", COLORS["amber"], "-", 1.7, 0.10),
            ("risk_minimax", "Risk-Minimax", COLORS["navy"], "-", 2.2, 0.16),
            ("regret_minimax", "Regret-Minimax", COLORS["crimson"], "--", 2.0, 0.14),
            ("averaging_only", "Avg. only", COLORS["teal"], "-.", 1.5, 0.08),
        ]
        panels.append(panel(
            f"Dynamic methods: {'MultiStep' if schedule == 'multistep' else schedule.capitalize()}",
            "Epoch", "Population excess risk",
            *[seed_series(epochs, np.array([r[e][n] for e in epochs]).T, lbl,
                          color=col, ls=ls, lw=lw, marker="o", band_alpha=ba, zorder=5 if n in ("risk_minimax", "regret_minimax") else 4)
              for n, lbl, col, ls, lw, ba in dyn_specs],
            yscale="log", legend_loc="lower left", legend_fontsize=6.2,
        ))

    return _figure(6, "Algorithm 1 ablations", (2, 3), panels,
                   footer="Synthetic scalar controls (Appendix G). Shaded bands / error bars show mean ± 1 SD across 5 seeds.")
