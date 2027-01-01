import math

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Patch
from matplotlib.ticker import NullFormatter
from mpl_toolkits.axes_grid1.inset_locator import inset_axes

from visualization.style import COLORS, draw_slope_triangle, method_label, palette, paper_style
from .data import best_constant, group_runs, mean_curve, methods


def draw_curve(ax, curve, label, band_alpha=0.16, **kwargs):
    """Plot mean curve with optional multi-seed mean +/- 1 SD band (no '(n=K)' clutter)."""
    if curve is None:
        return False
    x, mean, sd, _n = curve
    line, = ax.plot(x, mean, label=label, **kwargs)
    if sd is not None and band_alpha > 0:
        ax.fill_between(
            x, mean - sd, mean + sd,
            color=line.get_color(), alpha=band_alpha, linewidth=0, zorder=max(line.get_zorder() - 1, 1),
        )
    return True


def plot_metrics(runs, panels, selected=None, x="step", figsize=None,
                 style=None, band_alpha=0.16, ncols=3):
    if not runs:
        return None
    groups = group_runs(runs)
    figures = []
    with plt.rc_context(paper_style(**(style or {}))):
        for group in groups.values():
            available = []
            for table, metric, label, filters in panels:
                key = "ema_id" if table in ("hook", "spectrum", "prediction") else "method"
                names = methods(group, table, key)
                if selected is not None:
                    names = [name for name in selected if name in names]
                if not names and table == "secant":
                    names = [None]
                curves = [(name, mean_curve(group, table, metric, x, **filters,
                                            **({key: name} if name is not None else {})))
                          for name in names]
                curves = [(name, curve) for name, curve in curves if curve is not None]
                if curves:
                    available.append((label, curves))
            if not available:
                continue
            cols = min(ncols, len(available))
            rows = math.ceil(len(available) / cols)
            fig, axes = plt.subplots(rows, cols, figsize=figsize or (4.1 * cols, 3.1 * rows),
                                     squeeze=False, layout="constrained")
            for ax, (label, curves) in zip(axes.flat, available):
                many = len(curves) >= 4
                for name, curve in curves:
                    is_risk = (name in ("risk_minimax", "ours"))
                    is_regret = (name == "regret_minimax")
                    is_online = (name == "online")
                    kw = {}
                    if is_risk:
                        kw.update(color=COLORS["navy"], lw=2.2, zorder=5)
                        ba = band_alpha
                    elif is_regret:
                        kw.update(color=COLORS["crimson"], ls="--", lw=2.0, zorder=5)
                        ba = band_alpha
                    elif is_online:
                        kw.update(color=COLORS["slate"], ls="--", lw=1.3, zorder=2)
                        ba = min(band_alpha, 0.08)
                    else:
                        kw.update(lw=1.4 if many else 1.7)
                        ba = 0.07 if many else band_alpha
                    draw_curve(ax, curve, method_label(name) if name else label,
                               band_alpha=ba, **kw)
                ax.set(xlabel=x.replace("_", " ").capitalize(), ylabel=label)
                ax.legend(fontsize=7.2)
            for ax in list(axes.flat)[len(available):]:
                ax.remove()
            fig.suptitle(group[0]["config"].get("case") or group[0]["path"].name, fontweight="bold")
            figures.append(fig)
    if not figures:
        print("No matching measurements for these panels.")
    return figures


def plot_dynamics(runs, **kwargs):
    return plot_metrics(runs, [
        ("hook", "lag_norm", "Tracking lag", {}),
        ("hook", "tracking_ratio", "Tracking tightness", {}),
        ("hook", "historical", "Historical potential", {}),
        ("hook", "center_injection", "Center injection", {}),
        ("hook", "dissipation", "Dissipation", {}),
        ("spectrum", "tightness", "Spectral tightness", {}),
    ], **kwargs)


def plot_functional(runs, **kwargs):
    return plot_metrics(runs, [
        ("prediction", "error_sq", "Prediction discrepancy", {}),
        ("prediction", "A", r"Approximation error $A$", {}),
        ("prediction", "minus_J", r"Ensemble gain $-J$", {}),
        ("prediction", "P", r"Historical progress $P$", {}),
        ("prediction", "risk_change", "Risk change", {}),
        ("prediction", "residual", "Decomposition residual", {}),
    ], **kwargs)


def plot_generalization(runs, **kwargs):
    return plot_metrics(runs, [
        ("gap", "train_loss", "Training loss", {}),
        ("gap", "test_loss", "Test loss", {}),
        ("gap", "gap", "Generalization gap", {}),
        ("gap", "delta_train_loss", "Training loss change", {}),
        ("gap", "delta_test_loss", "Test loss change", {}),
        ("gap", "delta_gap", "Gap change", {}),
        ("replace_one", "parameter_l2", r"Parameter sensitivity $\|\widetilde{\boldsymbol{d}}_{T,i}\|$", {}),
        ("replace_one", "mean_absolute_loss_difference", r"Loss sensitivity $|\Delta\mathcal{L}_P|$", {}),
    ], **kwargs)


def plot_ablation(runs, metric="loss", split="val", **kwargs):
    selected = sorted({name for run in runs for name in run["tables"].get("eval", {}).get("method", [])
                       if not name.startswith("ema_")})
    return plot_metrics(runs, [("eval", metric, metric.capitalize(), {"split": split})],
                        selected=selected, **kwargs)


def plot_figure(data, *, figsize=None, style=None):
    """Render a multi-panel publication figure from structured panel specifications."""
    rows, cols = data["shape"]
    has_inset = any(p.get("inset") for p in data["panels"])
    use_constrained = not has_inset
    with plt.rc_context(paper_style(**(style or {}))):
        default_w = 3.55 * cols if cols >= 4 else 4.1 * cols
        default_h = 3.15 * rows + (0.65 if data.get("shared_legend", True) else 0.35)
        fig, axes = plt.subplots(
            rows, cols,
            figsize=figsize or (default_w, default_h),
            squeeze=False,
            layout="constrained" if use_constrained else None,
        )
        handles = {}
        for i, ax in enumerate(axes.flat):
            panel = data["panels"][i]
            ax.set_title(f"({chr(97 + i)}) {panel['title']}", loc="center", pad=6)
            ax.set(
                xlabel=panel.get("xlabel", ""),
                ylabel=panel.get("ylabel", ""),
                xscale=panel.get("xscale", "linear"),
                yscale=panel.get("yscale", "linear"),
            )
            if panel.get("grid_axis"):
                ax.grid(False)
                ax.grid(True, axis=panel["grid_axis"], zorder=0)

            # Background regime spans
            for sp in panel.get("hspans", []):
                ax.axhspan(sp["ymin"], sp["ymax"], color=sp.get("color", COLORS["teal"]),
                           alpha=sp.get("alpha", 0.055), zorder=0)
            for sp in panel.get("vspans", []):
                ax.axvspan(sp["xmin"], sp["xmax"], color=sp.get("color", COLORS["teal"]),
                           alpha=sp.get("alpha", 0.055), zorder=0)

            # Shaded fills between custom series
            for fl in panel.get("fills", []):
                lbl = fl.get("label")
                ax.fill_between(
                    fl["x"], fl["y1"], fl["y2"],
                    color=fl.get("color", COLORS["navy"]),
                    alpha=fl.get("alpha", 0.12),
                    linewidth=0,
                    zorder=fl.get("zorder", 1),
                    label=lbl if lbl else "_nolegend_",
                )
                if lbl and not lbl.startswith("_"):
                    handles.setdefault(lbl, Patch(facecolor=fl.get("color", COLORS["navy"]),
                                                  alpha=fl.get("alpha", 0.12), edgecolor="none"))

            # Reference lines
            if panel.get("zero"):
                ax.axhline(0, color=COLORS["ink"], lw=0.95, ls=":", zorder=2)
            for hl in panel.get("hlines", []):
                artist = ax.axhline(
                    hl["y"], color=hl.get("color", COLORS["ink"]),
                    ls=hl.get("ls", "--"), lw=hl.get("lw", 1.1), zorder=hl.get("zorder", 3),
                    label=hl.get("label", "_nolegend_"),
                )
                if hl.get("label") and not hl["label"].startswith("_"):
                    handles.setdefault(hl["label"], artist)
            for vl in panel.get("vlines", []):
                ax.axvline(
                    vl["x"], color=vl.get("color", COLORS["slate"]),
                    ls=vl.get("ls", ":"), lw=vl.get("lw", 1.0), zorder=vl.get("zorder", 2),
                )

            # Main data series
            plotted_series = []
            for j, s in enumerate(panel.get("series", [])):
                x, y = np.asarray(s["x"]), np.asarray(s["y"])
                color = s.get("color", palette()[j % len(palette())])
                label = s.get("label", "_nolegend_")
                ls = s.get("ls", "-")
                lw = s.get("lw", plt.rcParams["lines.linewidth"])
                marker = s.get("marker", None)
                ms = s.get("ms", plt.rcParams["lines.markersize"])
                zorder = s.get("zorder", 4)
                alpha = s.get("alpha", 1.0)
                band_alpha = s.get("band_alpha", 0.16)

                if s.get("kind") == "scatter":
                    if "c" in s:
                        sc = ax.scatter(
                            x, y, c=s["c"], cmap=s.get("cmap", "viridis"),
                            s=s.get("size", 32), marker=marker or "o",
                            edgecolors=s.get("edgecolors", "white"),
                            linewidths=s.get("edge_lw", 0.5),
                            alpha=alpha, zorder=zorder, label=label,
                        )
                        artist = sc
                        if s.get("colorbar"):
                            cbar = fig.colorbar(sc, ax=ax, pad=0.02, aspect=22)
                            cbar.set_label(s.get("cbar_label", ""), fontsize=7.6)
                            cbar.ax.tick_params(labelsize=6.8)
                    else:
                        artist = ax.scatter(
                            x, y, s=s.get("size", 28), color=color,
                            marker=marker or "o",
                            edgecolors=s.get("edgecolors", "white"),
                            linewidths=s.get("edge_lw", 0.45),
                            alpha=alpha, zorder=zorder, label=label,
                        )
                else:
                    plot_kw = dict(color=color, ls=ls, lw=lw, marker=marker, ms=ms,
                                   alpha=alpha, zorder=zorder, label=label)
                    if marker is not None:
                        plot_kw.setdefault("markeredgecolor", "white")
                        plot_kw.setdefault("markeredgewidth", 0.45)
                    artist, = ax.plot(x, y, **plot_kw)

                plotted_series.append((x, y, color, ls, lw))

                if "low" in s and "high" in s:
                    lo, hi = np.asarray(s["low"], float), np.asarray(s["high"], float)
                    if panel.get("yscale") == "log":
                        lo = np.maximum(lo, np.maximum(y, np.finfo(float).tiny) * 1e-3)
                    if s.get("errorbar"):
                        ax.errorbar(
                            x, y,
                            yerr=[np.maximum(y - lo, 0), np.maximum(hi - y, 0)],
                            fmt="none", ecolor=color, capsize=2.5, elinewidth=0.95,
                            alpha=min(alpha + 0.15, 1.0), zorder=zorder - 0.5,
                        )
                    elif band_alpha > 0:
                        ax.fill_between(x, lo, hi, color=color, alpha=band_alpha, linewidth=0, zorder=max(zorder - 1.5, 1))
                    if s.get("band_label"):
                        handles.setdefault(s["band_label"], Patch(facecolor=color, alpha=band_alpha, edgecolor="none"))
                if label and not label.startswith("_"):
                    handles.setdefault(label, artist)

            # Diagonal equality line WITHOUT forcing empty square axes unless square_equality=True
            if panel.get("equality") and panel.get("series"):
                x0, x1 = ax.get_xlim()
                y0, y1 = ax.get_ylim()
                if panel.get("square_equality", False):
                    lim = [min(x0, y0), max(x1, y1)]
                    xs_eq = np.geomspace(max(lim[0], 1e-12), lim[1], 60) if panel.get("xscale") == "log" else np.linspace(lim[0], lim[1], 60)
                    ax.plot(xs_eq, xs_eq, "--", color=COLORS["ink"], lw=1.1, zorder=2, label=panel.get("equality_label", "_nolegend_"))
                    ax.set(xlim=lim, ylim=lim)
                else:
                    lo_eq = max(x0, 1e-12) if panel.get("xscale") == "log" else x0
                    xs_eq = np.geomspace(lo_eq, x1, 60) if panel.get("xscale") == "log" else np.linspace(x0, x1, 60)
                    eq_line, = ax.plot(xs_eq, xs_eq, "--", color=COLORS["ink"], lw=1.1, zorder=2,
                                       label=panel.get("equality_label", "_nolegend_"))
                    if panel.get("equality_label"):
                        handles.setdefault(panel["equality_label"], eq_line)
                    if panel.get("shade_below_eq"):
                        ax.fill_between(xs_eq, y0, xs_eq, color=COLORS["teal"], alpha=0.05, zorder=0)
                    if panel.get("shade_above_eq"):
                        ax.fill_between(xs_eq, xs_eq, y1, color=panel.get("above_eq_color", COLORS["teal"]), alpha=0.05, zorder=0)

            # Limits & clean ticks
            if panel.get("xlim") is not None:
                ax.set_xlim(panel["xlim"])
            if panel.get("ylim") is not None:
                ax.set_ylim(panel["ylim"])
            if panel.get("xticks") is not None:
                ax.set_xticks(panel["xticks"])
                if panel.get("xticklabels") is not None:
                    ax.set_xticklabels(panel["xticklabels"])
            if panel.get("xscale") == "log" and (panel.get("xticks") is not None or panel.get("clean_log_ticks", True)):
                ax.xaxis.set_minor_formatter(NullFormatter())

            # Slope triangles
            for tri in panel.get("slope_triangles", []):
                draw_slope_triangle(
                    ax, tri["x0"], tri["y0"], tri["x1"], tri["slope"],
                    tri["label"], color=tri.get("color", "#34495E"), above=tri.get("above", False),
                )

            # Annotations & callouts
            for ann in panel.get("annotations", []):
                if "xy" in ann and "xytext" in ann:
                    ax.annotate(
                        ann["text"], xy=ann["xy"], xytext=ann["xytext"],
                        fontsize=ann.get("fontsize", 7.3), color=ann.get("color", COLORS["ink"]),
                        fontweight=ann.get("weight", "normal"), style=ann.get("style", "normal"),
                        ha=ann.get("ha", "left"), va=ann.get("va", "center"),
                        arrowprops=ann.get("arrowprops", dict(arrowstyle="->", color=ann.get("color", COLORS["ink"]), lw=0.85)),
                        zorder=8,
                    )
                else:
                    tx_kw = dict(
                        fontsize=ann.get("fontsize", 7.3), color=ann.get("color", COLORS["ink"]),
                        fontweight=ann.get("weight", "normal"), style=ann.get("style", "italic"),
                        ha=ann.get("ha", "left"), va=ann.get("va", "center"), zorder=8,
                    )
                    if ann.get("axes_coords"):
                        tx_kw["transform"] = ax.transAxes
                    ax.text(ann["x"], ann["y"], ann["text"], **tx_kw)

            # Corner badge
            if panel.get("badge"):
                b = panel["badge"]
                ax.text(
                    b.get("x", 0.96), b.get("y", 0.93), b["text"],
                    transform=ax.transAxes, ha=b.get("ha", "right"), va=b.get("va", "top"),
                    fontsize=b.get("fontsize", 7.2), color=b.get("color", COLORS["navy"]),
                    bbox=dict(boxstyle="round,pad=0.24", facecolor=b.get("facecolor", "#EDF4FA"),
                              edgecolor=b.get("edgecolor", "#B3CDE0"), lw=0.6),
                    zorder=8,
                )

            # Optional zoom-in inset
            if panel.get("inset"):
                ins = panel["inset"]
                axins = inset_axes(
                    ax, width="100%", height="100%",
                    bbox_to_anchor=ins.get("bbox", (0.39, 0.24, 0.44, 0.44)),
                    bbox_transform=ax.transAxes,
                )
                idxs = ins.get("series_indices", range(len(plotted_series)))
                for idx_s in idxs:
                    if idx_s < len(plotted_series):
                        sx, sy, scol, sls, slw = plotted_series[idx_s]
                        mask = (sx >= ins["xlim"][0]) & (sx <= ins["xlim"][1])
                        axins.plot(sx[mask], sy[mask], color=scol, ls=sls, lw=min(slw, 1.3))
                axins.set_yscale(panel.get("yscale", "linear"))
                axins.set_xlim(ins["xlim"])
                if ins.get("xticks") is not None:
                    axins.set_xticks(ins["xticks"])
                axins.set_title(ins.get("title", "Zoom"), fontsize=6.8, pad=2)
                axins.tick_params(labelsize=6.3, length=2)
                axins.spines["top"].set_visible(False)
                axins.spines["right"].set_visible(False)
                axins.grid(True, axis="y", alpha=0.35, lw=0.4)

            if not panel.get("series"):
                ax.text(0.5, 0.5, panel.get("missing", "No measured observations"), ha="center", va="center",
                        transform=ax.transAxes, color=COLORS["slate"], fontsize=9, wrap=True)
            if panel.get("note"):
                ax.text(0.02, 0.98, panel["note"], transform=ax.transAxes, ha="left", va="top",
                        fontsize=7.0, color="#4A5568",
                        bbox=dict(facecolor="white", edgecolor="#DCE3EA", alpha=0.88, pad=1.8, lw=0.5))

            if (panel.get("local_legend") or not data.get("shared_legend", True)) and panel.get("series"):
                loc_h, loc_l = ax.get_legend_handles_labels()
                if loc_l:
                    leg_kw = dict(
                        loc=panel.get("legend_loc", "best"),
                        fontsize=panel.get("legend_fontsize", 6.8),
                        ncol=panel.get("legend_cols", 1),
                        handlelength=1.45,
                        columnspacing=0.8,
                    )
                    if panel.get("legend_bbox") is not None:
                        leg_kw["bbox_to_anchor"] = panel["legend_bbox"]
                    ax.legend(**leg_kw)

        if data.get("legend"):
            labels = [k for k in data["legend"] if k in handles]
        else:
            labels = list(handles)

        if labels and data.get("shared_legend", True):
            fig.legend(
                [handles[k] for k in labels], labels,
                loc="upper center", bbox_to_anchor=(0.5, 0.945),
                ncol=min(data.get("legend_cols", 5), len(labels)),
                fontsize=7.8, frameon=False,
            )
            nrows = int(np.ceil(len(labels) / data.get("legend_cols", 5)))
            if use_constrained:
                fig.get_layout_engine().set(rect=(0, 0, 1, 1 - (0.09 + 0.035 * nrows)))
            else:
                fig.subplots_adjust(left=0.055, right=0.985, top=0.88 - 0.03 * nrows, bottom=0.10, wspace=0.31, hspace=0.38)
            fig.suptitle(data["title"], fontsize=11.0, fontweight="bold", y=0.985)
        else:
            if not use_constrained:
                fig.subplots_adjust(left=0.055, right=0.985, top=0.89, bottom=0.10, wspace=0.31, hspace=0.38)
            fig.suptitle(data["title"], fontsize=11.0, fontweight="bold", y=0.99 if not use_constrained else None)

        if data.get("footer"):
            fig.supxlabel(data["footer"], fontsize=7.6, color="#5A6673")
    return fig


def plot_scaling(observations, **kwargs):
    return plot_figure(observations, **kwargs)
