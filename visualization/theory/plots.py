import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import NullFormatter
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

from visualization.style import COLORS, draw_slope_triangle, palette, paper_style


def band(ax, x, values, label, alpha=0.16, **kwargs):
    """Plot mean curve with multi-seed mean +/- 1 SD shaded band."""
    values = np.asarray(values, float)
    mean = values.mean(axis=0)
    line, = ax.plot(x, mean, label=label, **kwargs)
    if len(values) > 1 and alpha > 0:
        sd = values.std(axis=0, ddof=1)
        lo = mean - sd
        if ax.get_yscale() == "log":
            lo = np.maximum(lo, np.maximum(mean, np.finfo(float).tiny) * 1e-3)
        ax.fill_between(x, lo, mean + sd, color=line.get_color(), alpha=alpha,
                        linewidth=0, zorder=max(line.get_zorder() - 1, 1))
    return line


def plot_dynamics(data, figsize=(11.2, 7.0), style=None):
    sched_colors = {
        "constant": COLORS["slate"],
        "increasing": COLORS["amber"],
        "decreasing": COLORS["teal"],
        "piecewise": COLORS["purple"],
        "oscillating": COLORS["gold"],
    }
    with plt.rc_context(paper_style(**(style or {}))):
        fig, axes = plt.subplots(2, 2, figsize=figsize, layout="constrained")
        a, b, c, d = axes.flat
        n_sched = len(data["schedules"])
        ba = 0.07 if n_sched >= 4 else 0.16
        for idx, (name, row) in enumerate(data["schedules"].items()):
            label = name.capitalize()
            col = sched_colors.get(name, palette()[idx % len(palette())])
            ls = "--" if name == "constant" else "-"
            lw = 1.9 if name == "piecewise" else 1.5
            a.plot(data["step"], row["beta"], label=label, color=col, ls=ls, lw=lw)
            band(b, data["step"], row["lag"] / np.maximum(row["bound"], 1e-15), label,
                 alpha=ba, color=col, ls=ls, lw=lw)
            band(c, data["step"], row["potential"], label, alpha=ba, color=col, ls=ls, lw=lw)
            eig = row["eigenvalues"]
            d.plot(np.arange(1, len(eig) + 1), eig, label=label, color=col, ls=ls, lw=lw)

        a.set(xlabel="Step $t$", ylabel=r"Decay $\beta_t$", title="(a) Time-varying schedules")
        b.axhline(1.0, color=COLORS["ink"], ls="--", lw=1.15)
        b.set(xlabel="Step $t$", ylabel=r"$\|\boldsymbol{e}_t\| / U_t$", ylim=(0, 1.16),
              title="(b) Tracking tightness")
        b.text(data["step"][-1] * 0.98, 1.03, "Theoretical bound = 1", color=COLORS["ink"],
               fontsize=7.2, ha="right", va="bottom", style="italic")
        c.set(xlabel="Step $t$", ylabel=r"Historical potential $c_t$", title="(c) Moving quadratic geometry")
        d.set(xlabel="Eigenvalue rank $i$", ylabel=r"$\lambda_i(\boldsymbol{M}_T)$", yscale="log",
              title=r"(d) Finite-time spectrum of $\boldsymbol{M}_T$")
        for ax in axes.flat:
            ax.legend(fontsize=7.2, ncol=2)
        return fig


def plot_optimizer_maps(data, figsize=(5.8, 3.8), style=None):
    opt_styles = {
        "SGD": dict(color=COLORS["navy"], lw=2.1, ls="-", zorder=5),
        "Momentum": dict(color=COLORS["purple"], lw=1.7, ls="-", zorder=4),
        "NS-Muon (finite NS)": dict(color=COLORS["teal"], lw=1.9, ls="-", zorder=5),
        "Adam (first step)": dict(color=COLORS["amber"], lw=1.9, ls="-", zorder=4),
        "Sign / normalized / polar": dict(color=COLORS["crimson"], lw=1.7, ls="--", zorder=5),
    }
    with plt.rc_context(paper_style(**(style or {}))):
        fig, ax = plt.subplots(figsize=figsize, layout="constrained")
        for idx, (name, values) in enumerate(data["sensitivity"].items()):
            st = opt_styles.get(name, dict(color=palette()[idx % len(palette())], lw=1.6))
            ax.loglog(data["h"], values, label=name, **st)
        draw_slope_triangle(ax, 1e-6, 5e3, 1e-4, slope=-1.0, label="slope = -1", above=False)
        ax.set(xlabel=r"Perturbation scale $h$", ylabel=r"Conditional sensitivity $\kappa_t(h)$",
               title="Conditional optimizer sensitivity")
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.legend(fontsize=7.2, loc="lower left")
        return fig


def plot_functional(data, figsize=(12.2, 3.8), style=None):
    with plt.rc_context(paper_style(**(style or {}))):
        fig, (a, b, c) = plt.subplots(1, 3, figsize=figsize, layout="constrained")
        a.set_yscale("log")
        band(a, data["scales"], data["errors"], "Prediction discrepancy", alpha=0.16,
             color=COLORS["navy"], lw=2.0, zorder=5)
        band(a, data["scales"], data["bounds"], r"Curvature bound $\frac{1}{2}L_f c_T$", alpha=0.10,
             color=COLORS["amber"], ls="--", lw=1.7, zorder=4)
        a.set(xscale="log", xlabel="Nonlinear frequency $k$", ylabel="Absolute discrepancy",
              title="(a) Second-order approximation")
        a.xaxis.set_minor_formatter(NullFormatter())
        draw_slope_triangle(a, float(data["scales"][1]), float(data["bounds"].mean(0)[1]) * 2.2,
                            float(data["scales"][min(4, len(data["scales"]) - 1)]), slope=2.0,
                            label="slope = 2", above=True)

        decomp_styles = [
            (r"Approx. error $A$", COLORS["amber"], "-", 1.6, 0.08),
            (r"Ensemble gain $-J$", COLORS["teal"], "-", 1.6, 0.08),
            (r"Progress $P$", COLORS["purple"], "--", 1.5, 0.08),
            (r"Total ($A-J+P$)", COLORS["navy"], "-", 2.2, 0.16),
        ]
        for i, (label, col, ls, lw, ba) in enumerate(decomp_styles):
            band(b, data["drifts"], data["risks"][:, :, i], label, alpha=ba, color=col, ls=ls, lw=lw)
        b.axhline(0, color=COLORS["ink"], ls=":", lw=0.95)
        b.set(xlabel="Historical drift", ylabel="Signed risk difference", title="(b) Exact risk decomposition")

        ar_cols = [COLORS["slate"], COLORS["amber"], COLORS["teal"], COLORS["purple"], COLORS["navy"]]
        for idx, (beta, values) in enumerate(data["ratios"].items()):
            c.plot(data["rho"], values, label=rf"$\beta={beta:g}$",
                   color=ar_cols[idx % len(ar_cols)], lw=1.8)
        c.set(xlabel=r"AR(1) correlation $\rho$", ylabel="Variance ratio", title="(c) Correlated history")
        for ax in (a, b, c):
            ax.legend(fontsize=7.0)
        return fig


def plot_generalization(data, figsize=(12.2, 3.8), style=None):
    cols = [COLORS["slate"], COLORS["amber"], COLORS["teal"], COLORS["navy"]]
    with plt.rc_context(paper_style(**(style or {}))):
        fig, (a, b, c) = plt.subplots(1, 3, figsize=figsize, layout="constrained")
        for idx, (beta, row) in enumerate(data["curves"].items()):
            label = "Online" if beta == 0 else rf"$\beta={beta:g}$"
            col = cols[idx % len(cols)]
            ls = "--" if beta == 0 else "-"
            lw = 2.1 if idx == len(data["curves"]) - 1 else 1.6
            a.semilogx(data["horizons"], row["gap"], label=label, color=col, ls=ls, lw=lw)
            b.loglog(data["horizons"], row["risk"], label=label, color=col, ls=ls, lw=lw)
            c.semilogy(data["ages"], row["exposure"], label=label, color=col, ls=ls, lw=lw)
        a.set(xlabel="Optimizer steps $T$", ylabel=r"Expected gap $\widetilde{\gamma}_T$",
              title="(a) Generalization gap")
        b.set(xlabel="Optimizer steps $T$", ylabel=r"Pop. excess risk $\mathcal{E}_P$",
              title="(b) Population excess risk")
        c.axhline(1.0, color=COLORS["ink"], ls="--", lw=1.1)
        c.axhspan(1e-3, 1.0, color=COLORS["teal"], alpha=0.055, zorder=0)
        c.set(xlabel="Exposure age $T - s$", ylabel=r"$H_{T,s}(r) / r^{T-s}$",
              title="(c) Retained exposure")
        for ax in (a, b):
            ax.xaxis.set_minor_formatter(NullFormatter())
        for ax in (a, b, c):
            ax.legend(fontsize=7.2)
        return fig


def plot_sampling(data, figsize=(12.2, 6.2), style=None):
    cols = [COLORS["slate"], COLORS["amber"], COLORS["teal"], COLORS["navy"]]
    with plt.rc_context(paper_style(**(style or {}))):
        fig, axes = plt.subplots(2, 3, figsize=figsize, layout="constrained")
        ba = 0.08 if len(data["decays"]) >= 4 else 0.16
        for row, (sampling, values) in enumerate(data["results"].items()):
            for col_i, (key, label) in enumerate((
                ("risk", "Population excess risk"),
                ("gap", "Generalization gap"),
                ("sensitivity", "Replace-one response"),
            )):
                ax = axes[row, col_i]
                for i, beta in enumerate(data["decays"]):
                    is_online = (beta == 0)
                    is_main = (i == len(data["decays"]) - 1)
                    band(
                        ax, data["epoch"], values[key][:, i, :],
                        "Online" if is_online else rf"$\beta={beta:g}$",
                        alpha=0.16 if is_main else ba,
                        color=cols[i % len(cols)],
                        ls="--" if is_online else "-",
                        lw=2.0 if is_main else 1.5,
                    )
                ax.set(xlabel="Epoch", ylabel=label,
                       title=f"({chr(97 + row * 3 + col_i)}) {sampling.upper()} — {label}")
                ax.legend(fontsize=7.0)
        return fig


def plot_quadratic_landscape(data, figsize=None, style=None):
    with plt.rc_context(paper_style(**(style or {}))):
        fig, axes = plt.subplots(
            len(data["horizons"]), len(data["batches"]),
            squeeze=False,
            figsize=figsize or (4.0 * len(data["batches"]), 3.4 * len(data["horizons"])),
            sharex=True, sharey=True, layout="constrained",
        )
        for i, T in enumerate(data["horizons"]):
            for j, B in enumerate(data["batches"]):
                ax = axes[i, j]
                z = data["risk"][T, B]
                h, lr = data["memory"], data["lrs"]
                cf = ax.contourf(h, lr, z, levels=np.linspace(-1, 1, 41),
                                 cmap="RdBu_r", vmin=-1, vmax=1)
                if z[:, 1:].min() < 0 < z[:, 1:].max():
                    ax.contour(h[1:], lr, z[:, 1:], levels=[0], colors=COLORS["ink"], linewidths=1.0)
                idx = np.argmin(z, axis=1)
                good = (idx > 0) & (idx < len(h) - 1)
                ax.plot(np.where(good, h[idx], np.nan), lr, color=COLORS["ink"], ls=":", lw=1.4,
                        label=r"Optimal $H^\star(\eta)$")
                ax.set(xscale="log", yscale="log", title=f"$B={B},\\; T={T}$",
                       xlabel="EMA memory $H$ (steps)", ylabel=r"Learning rate $\eta$")
                ax.xaxis.set_minor_formatter(NullFormatter())
                ax.grid(False)
                if i == 0 and j == 0:
                    ax.legend(fontsize=6.8, loc="lower left")
        cbar = fig.colorbar(cf, ax=axes, label="(EMA risk $-$ Online risk) / (EMA risk $+$ Online risk)")
        cbar.ax.tick_params(labelsize=7.5)
        return fig


def plot_calibration(data, figsize=(10.2, 3.8), style=None):
    p_styles = {
        1.0: (COLORS["slate"], "-.", 1.5),
        1.5: (COLORS["amber"], "-", 1.7),
        2.0: (COLORS["navy"], "-", 2.2),
        3.0: (COLORS["teal"], "--", 1.7),
        4.0: (COLORS["purple"], ":", 1.5),
    }
    with plt.rc_context(paper_style(**(style or {}))):
        fig, (a, b) = plt.subplots(1, 2, figsize=figsize, layout="constrained")
        a.loglog(data["ratio"], data["memory"], color=COLORS["navy"], lw=2.1, label=r"Calibrated $H_\infty$")
        a.loglog(data["ratio"], data["ratio"], color=COLORS["slate"], ls=":", lw=1.5, label="One-epoch memory ($N/b$)")
        draw_slope_triangle(a, 15.0, 6.0, 120.0, slope=1.0, label="slope = 1", above=False)
        a.set(xlabel="$N / b$", ylabel="Memory $H$ (steps)", title="(a) Stability calibration")
        a.xaxis.set_minor_formatter(NullFormatter())
        a.legend(fontsize=7.2)

        for idx, (key, rate) in enumerate(data["rates"].items()):
            if key in ("risk_minimax", "regret_minimax"):
                col = COLORS["navy"] if key == "risk_minimax" else COLORS["crimson"]
                lbl = "Risk-Minimax" if key == "risk_minimax" else "Regret-Minimax"
                ls, lw, zo = ("-" if key == "risk_minimax" else "--"), 2.1, 5
            else:
                p = float(key)
                col, ls, lw = p_styles.get(p, (palette()[idx % len(palette())], "-", 1.6))
                lbl = rf"$p={p:g}$ (minimax)" if p == 2.0 else rf"$p={p:g}$"
                zo = 5 if p == 2.0 else 4
            b.semilogy(data["step"], rate, label=lbl, color=col, ls=ls, lw=lw, zorder=zo)
        has_minimax = any(k in ("risk_minimax", "regret_minimax") for k in data["rates"])
        b.set(xlabel="Optimizer steps $t$", ylabel=r"Update weight $\delta_t = 1 - \beta_t$",
              title="(b) Algorithm 1 minimax schedules" if has_minimax else "(b) Algorithm 1 schedule across $p$")
        b.legend(fontsize=7.2)
        return fig


def plot_spectral_endpoints(data, figsize=(10.2, 3.8), style=None):
    cols = [COLORS["slate"], COLORS["amber"], COLORS["teal"], COLORS["purple"], COLORS["navy"]]
    with plt.rc_context(paper_style(**(style or {}))):
        fig, axes = plt.subplots(1, 2, figsize=figsize, layout="constrained")
        for idx, (beta, row) in enumerate(data["results"].items()):
            col = cols[idx % len(cols)]
            for i, ax in enumerate(axes):
                ax.loglog(data["horizons"], row["eigenvalues"][:, i], color=col, lw=1.8,
                          label=rf"$\beta={beta:g}$")
                ax.scatter(data["horizons"], row["ratios"][:, i], color=col, s=18,
                           edgecolors="white", linewidths=0.45, zorder=5)
        for idx, (ax, label) in enumerate(zip(axes, ("Minimum", "Maximum"))):
            ax.set(xlabel="Horizon $T$", ylabel=r"Variance / weighted update energy",
                   title=f"({chr(97 + idx)}) {label} eigenvalue & attained ratio")
            ax.xaxis.set_minor_formatter(NullFormatter())
            ax.legend(fontsize=7.2)
        return fig


def plot_one_epoch(data, figsize=(10.2, 3.8), style=None):
    cols = [COLORS["slate"], COLORS["purple"], COLORS["teal"], COLORS["amber"], COLORS["navy"]]
    with plt.rc_context(paper_style(**(style or {}))):
        fig, axes = plt.subplots(1, 2, figsize=figsize, layout="constrained")
        ba = 0.08 if len(data["results"]) >= 4 else 0.16
        for idx, (N, row) in enumerate(data["results"].items()):
            col = cols[idx % len(cols)]
            is_main = (idx == len(data["results"]) - 1)
            for ax, key in zip(axes, ("risk", "sensitivity")):
                band(ax, data["memory_epochs"], row[key], f"$N={N}$",
                     alpha=0.16 if is_main else ba, color=col, lw=2.1 if is_main else 1.5)
        for idx, (ax, label) in enumerate(zip(axes, ("Risk / online risk", "Sensitivity / online sensitivity"))):
            ax.axhline(1.0, color=COLORS["ink"], ls="--", lw=1.1)
            ax.axvline(1.0, color=COLORS["slate"], ls=":", lw=1.1)
            ax.axhspan(0.0, 1.0, color=COLORS["teal"], alpha=0.055, zorder=0)
            ax.set(xscale="log", xlabel="Memory (epochs)", ylabel=label,
                   title=f"({chr(97 + idx)}) One-epoch transition: {label.split()[0].lower()}")
            ax.xaxis.set_minor_formatter(NullFormatter())
            ax.legend(fontsize=7.0)
        return fig


def plot_moving_potential_3d(steps=120, beta=0.94, seed=7, figsize=(8.2, 5.4), style=None):
    """Flagship 3D glass-slice spacetime illustration of the moving quadratic potential (Theorem 2.1)."""
    rng = np.random.default_rng(seed)
    t = np.arange(steps)
    w = np.cumsum(0.045 * np.cos(t / 14.0) + rng.normal(0, 0.08, steps))
    m = np.empty(steps)
    c_pot = np.empty(steps)
    m[0], c_pot[0] = w[0], 0.0
    for k in range(1, steps):
        pre = (m[k - 1] - w[k]) ** 2
        m[k] = beta * m[k - 1] + (1 - beta) * w[k]
        c_pot[k] = beta * c_pot[k - 1] + 0.5 * beta * (1 - beta) * pre

    with plt.rc_context(paper_style(**(style or {}))):
        fig = plt.figure(figsize=figsize)
        ax = fig.add_subplot(111, projection="3d")
        ax.set_facecolor("white")

        w_span = np.linspace(w.min() - 0.6, w.max() + 0.6, 80)
        slice_steps = np.linspace(10, steps - 1, 7, dtype=int)
        for s_idx in slice_steps:
            pot_curve = c_pot[s_idx] + 0.5 * (w_span - m[s_idx]) ** 2
            ax.plot(np.full_like(w_span, s_idx), w_span, pot_curve,
                    color=COLORS["navy"], lw=1.1, alpha=0.55)
            verts = [list(zip(np.full_like(w_span, s_idx), w_span, pot_curve)) +
                     [(s_idx, w_span[-1], 0.0), (s_idx, w_span[0], 0.0)]]
            poly = Poly3DCollection(verts, facecolor=COLORS["navy"], alpha=0.07, edgecolor="none")
            ax.add_collection3d(poly)

        ax.plot(t, w, np.zeros_like(t), color=COLORS["slate"], lw=1.1, ls="--", label=r"Online iterate $\boldsymbol{w}_t$")
        ax.plot(t, m, c_pot, color=COLORS["navy"], lw=2.3, label=r"EMA center $(\boldsymbol{m}_t, c_t)$")
        ax.scatter(slice_steps, m[slice_steps], c_pot[slice_steps], color=COLORS["amber"], s=28,
                   edgecolors="white", linewidths=0.5, zorder=6, label="Potential valley")

        ax.set(xlabel="Step $t$", ylabel=r"Parameter $\boldsymbol{w}$", zlabel=r"Moving potential $V_t(\boldsymbol{w})$",
               title=r"Moving quadratic potential $V_t(\boldsymbol{w}) = c_t + \frac{1}{2}\|\boldsymbol{w} - \boldsymbol{m}_t\|^2$")
        ax.view_init(elev=24, azim=-58)
        ax.legend(fontsize=7.5, loc="upper left")
        return fig
