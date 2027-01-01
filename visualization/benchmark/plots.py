import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import NullFormatter

from visualization.style import COLORS, method_label, paper_style
from visualization.empirical.data import group_runs, mean_curve, methods
from visualization.empirical.plots import draw_curve
from .data import decay_grid


def plot_benchmark(runs, metric="top1", split="test", cfg_scale=1., at=None,
                   selected=None, figsize=(10.2, 3.8), style=None, band_alpha=0.16,
                   tolerance=0.005):
    """Plot benchmark evaluation trajectories (left) and constant-EMA sweep / comparison (right)."""
    if not runs:
        return None
    figures = []
    higher_is_better = (metric == "top1")

    with plt.rc_context(paper_style(**(style or {}))):
        for group in group_runs(runs).values():
            filters = {"cfg_scale": cfg_scale} if split == "fid" else {}
            if split == "fid":
                for key in ("solver", "sample_steps", "sample_size", "num_samples", "sampling_seed"):
                    if key in group[0]["config"] and all(key in r["tables"].get("eval", {}) for r in group):
                        filters[key] = group[0]["config"][key]
            grid = decay_grid(group, metric, split, at=at, **filters)
            if grid is None:
                continue
            fig, (a, b) = plt.subplots(1, 2, figsize=figsize, layout="constrained")

            all_names = methods(group, "eval")
            best_const = grid["best"]
            const_names = [n for n in all_names if n.startswith("ema_")]

            # Default to a clean core trajectory panel: Risk/Regret-Minimax, Best Const.*, Suboptimal Const. (if >=2), Online.
            if selected is None:
                ours_names = [n for n in ("risk_minimax", "regret_minimax", "ours") if n in all_names]
                subopt = None
                if len(const_names) >= 2:
                    best_m = 1.0 / (1.0 - float(best_const[4:]))
                    subopt = max(const_names, key=lambda n: abs(np.log(1.0 / (1.0 - float(n[4:])) / best_m)))
                    if subopt == best_const:
                        subopt = None
                plot_names = [n for n in ["online", subopt, best_const, *ours_names] if n and n in all_names]
            else:
                plot_names = [n for n in all_names if n in selected]

            for name in plot_names:
                c = mean_curve(group, "eval", metric, method=name, split=split, **filters)
                if name in ("risk_minimax", "regret_minimax", "ours"):
                    col = COLORS["crimson"] if name == "regret_minimax" else COLORS["navy"]
                    ls = "--" if name == "regret_minimax" else "-"
                    draw_curve(a, c, method_label(name), band_alpha=band_alpha,
                               color=col, ls=ls, lw=2.2, zorder=5)
                elif name == best_const:
                    lbl = method_label(name) if len(const_names) == 1 else f"Best Const.* ({method_label(name)})"
                    draw_curve(a, c, lbl, band_alpha=0.12,
                               color=COLORS["amber"], lw=1.8, zorder=4)
                elif name == "online":
                    draw_curve(a, c, "Online", band_alpha=0.07,
                               color=COLORS["slate"], ls="--", lw=1.3, zorder=2)
                else:
                    draw_curve(a, c, f"Subopt. ({method_label(name)})" if selected is None else method_label(name),
                               band_alpha=0.07, color=COLORS["purple"], ls=":", lw=1.3, zorder=3)

            a.set(xlabel="Optimizer steps", ylabel=metric.capitalize(), title="(a) Evaluation trajectories")
            a.legend(fontsize=7.2, loc="best")

            # Panel (b): Multi-decay sweep when >= 2 constant EMAs exist; clean endpoint comparison when only 1 exists.
            constants = [row for row in grid["rows"] if row["method"].startswith("ema_")]
            if len(constants) <= 1:
                order_rows = []
                for row in grid["rows"]:
                    m = row["method"]
                    if m == "online" or m.startswith("ema_") or m in ("risk_minimax", "regret_minimax", "ours"):
                        prio = 0 if m == "online" else (1 if m.startswith("ema_") else (2 if m != "regret_minimax" else 3))
                        order_rows.append((prio, m, row))
                order_rows.sort(key=lambda x: (x[0], x[1]))
                xs = np.arange(len(order_rows))
                labels = []
                for xi, (_, m, row) in zip(xs, order_rows):
                    col = COLORS["crimson"] if m == "regret_minimax" else (
                        COLORS["navy"] if m in ("risk_minimax", "ours") else (
                            COLORS["amber"] if m.startswith("ema_") else COLORS["slate"]
                        )
                    )
                    b.errorbar(xi, row["mean"], yerr=(row["sd"] or 0.0) if (row["sd"] or 0.0) > 0 else None,
                               fmt="o", color=col, ecolor=col, capsize=3.5, elinewidth=1.2, ms=6.2,
                               markeredgecolor="white", markeredgewidth=0.6, zorder=5)
                    labels.append(method_label(m))
                b.set_xticks(xs)
                b.set_xticklabels(labels)
                b.set_xlim(-0.5, max(len(xs) - 0.5, 0.5))
                b.set(xlabel="Method", ylabel=metric.capitalize(),
                      title=f"(b) Step {grid['step']:,} | Endpoint comparison")
                b.grid(True, axis="y")
                b.grid(False, axis="x")
            else:
                memory = np.array([1.0 / (1.0 - float(row["method"][4:])) for row in constants], float)
                mean = np.array([row["mean"] for row in constants], float)
                sd = np.array([row["sd"] or 0.0 for row in constants], float)
                order = np.argsort(memory)
                memory, mean, sd = memory[order], mean[order], sd[order]

                best_val = np.max(mean) if higher_is_better else np.min(mean)
                tol_abs = tolerance * max(abs(best_val), 1e-6)
                good = (mean >= best_val - tol_abs) if higher_is_better else (mean <= best_val + tol_abs)
                if np.any(good) and memory[good].min() < memory[good].max():
                    b.axvspan(memory[good].min(), memory[good].max(),
                              color=COLORS["amber"], alpha=0.10, zorder=0,
                              label=r"Near-optimal $B_\varepsilon$")
                b.errorbar(memory, mean, yerr=sd, color=COLORS["ink"], marker="o", ms=4.2,
                           lw=1.5, capsize=2.5, elinewidth=0.9, zorder=4, label="Constant EMA")

                for row in grid["rows"]:
                    m_val, s_val = row["mean"], row["sd"] or 0.0
                    m_name = row["method"]
                    if m_name in ("risk_minimax", "regret_minimax", "ours") and (selected is None or m_name in selected):
                        col = COLORS["crimson"] if m_name == "regret_minimax" else COLORS["navy"]
                        ls = "--" if m_name == "regret_minimax" else "-"
                        b.axhline(m_val, color=col, ls=ls, lw=2.0, zorder=5,
                                  label=method_label(m_name))
                        if s_val > 0:
                            b.axhspan(m_val - s_val, m_val + s_val, color=col,
                                      alpha=band_alpha, zorder=1)
                    elif m_name == "online":
                        b.axhline(m_val, color=COLORS["slate"], ls="--", lw=1.3, zorder=3, label="Online")

                b.set(xscale="log", xlabel="EMA memory $H$ (steps)", ylabel=metric.capitalize(),
                      title=f"(b) Step {grid['step']:,} | {'Oracle' if split in ('test', 'fid') else 'Best'}: $\\beta={grid['best'][4:]}$")
                b.xaxis.set_minor_formatter(NullFormatter())
                b.legend(fontsize=7.2, loc="best")

            fig.suptitle(group[0]["config"].get("case") or group[0]["path"].name, fontweight="bold")
            figures.append(fig)
    if not figures:
        print("No common evaluation grid.")
    return figures


def plot_cross_benchmark_regret(entries, *, title="Cross-benchmark regret: Ours vs. Best Constant EMA",
                                xlabel="Paired regret (Ours $-$ Best Const.*)",
                                figsize=(6.6, 3.6), style=None):
    """Forest / dot-whisker plot summarizing Ours vs. best constant EMA across benchmarks.

    ``entries`` is a list of dicts with keys ``label``, ``mean``, ``sd`` (optional),
    and optional ``category``. Negative regret indicates Ours outperforms best constant EMA.
    """
    if not entries:
        return None
    with plt.rc_context(paper_style(**(style or {}))):
        fig, ax = plt.subplots(figsize=figsize, layout="constrained")
        y = np.arange(len(entries))[::-1]
        means = np.array([float(e["mean"]) for e in entries])
        sds = np.array([float(e.get("sd") or 0.0) for e in entries])

        lo = min(float(np.min(means - sds)), 0.0)
        hi = max(float(np.max(means + sds)), 0.0)
        pad = max((hi - lo) * 0.16, 1e-4)
        ax.set_xlim(lo - pad, hi + pad)
        ax.axvspan(lo - pad, 0.0, color=COLORS["teal"], alpha=0.06, zorder=0)
        ax.axvline(0.0, color=COLORS["ink"], ls="--", lw=1.1, zorder=2)

        for yi, m, s, e in zip(y, means, sds, entries):
            col = COLORS["navy"] if m <= 0 else COLORS["amber"]
            ax.errorbar(m, yi, xerr=s if s > 0 else None, fmt="o", color=col,
                        ecolor=col, capsize=3.0, elinewidth=1.2, ms=5.5,
                        markeredgecolor="white", markeredgewidth=0.5, zorder=5)

        ax.set_yticks(y)
        ax.set_yticklabels([e["label"] for e in entries])
        ax.set(xlabel=xlabel, title=title)
        ax.grid(True, axis="x")
        ax.grid(False, axis="y")
        ax.text(0.03, 0.05, r"$\leftarrow$ Ours better (< 0)", transform=ax.transAxes,
                fontsize=7.3, color=COLORS["teal"], ha="left", va="bottom", style="italic")
        return fig


def plot_samples(samples, figsize=None, style=None):
    if not samples:
        return None
    with plt.rc_context(paper_style(**(style or {}))):
        fig, axes = plt.subplots(1, len(samples), squeeze=False,
                                 figsize=figsize or (3 * len(samples), 3), layout="constrained")
        for ax, (name, image) in zip(axes.flat, samples.items()):
            ax.imshow(image)
            ax.set_title(method_label(name))
            ax.axis("off")
        return fig
