import json
import re
from collections import defaultdict
from pathlib import Path

import numpy as np
import yaml
from visualization.style import COLORS, palette


def load_run(path):
    path = Path(path)
    if path.is_dir():
        path = path / "data" / "results.npz"
    with np.load(path, allow_pickle=False) as archive:
        meta = json.loads(archive["meta_json"].item())
        if meta["version"] != 1:
            raise ValueError("Unknown results format")
        return {table: {key: archive[f"{table}__{key}"].copy() for key in keys}
                for table, keys in meta["tables"].items()}


def load_runs(root, **filters):
    root = Path(root)
    paths = [root] if root.is_file() else sorted(root.rglob("results.npz"))
    runs = []
    for path in paths:
        directory = path.parent.parent
        config = yaml.safe_load((directory / "config.yaml").read_text(encoding="utf-8"))
        if any(config.get(key) != value for key, value in filters.items()):
            continue
        tables = load_run(path)
        hook = tables.get("hook")
        if hook is not None and {"lag_norm", "bound"} <= hook.keys():
            hook["tracking_ratio"] = np.divide(hook["lag_norm"], hook["bound"],
                out=np.full_like(hook["bound"], np.nan, dtype=float), where=hook["bound"] > 0)
        prediction = tables.get("prediction")
        if prediction is not None and "J" in prediction:
            prediction["minus_J"] = -prediction["J"]
        gap = tables.get("gap")
        if gap is not None and {"step", "method", "train_loss", "test_loss", "gap"} <= gap.keys():
            online = {step: i for i, step in enumerate(gap["step"]) if gap["method"][i] == "online"}
            for key in ("train_loss", "test_loss", "gap"):
                gap["delta_"+key] = np.array([
                    value-gap[key][online[step]] if step in online else np.nan
                    for step, value in zip(gap["step"], gap[key])
                ])
        parts = directory.parts
        group = "/".join("replace" if p.startswith("replace_") else p
                         for p in parts if not p.startswith("seed_"))
        runs.append(dict(path=directory, config=config, tables=tables, group=group))
    if not runs:
        print(f"No matching results: {root}")
    return runs


def group_runs(runs):
    groups = {}
    for run in runs:
        config = run["config"]
        keys = ("dataset", "model", "optim", "scheduler", "lr", "momentum", "betas",
                "weight_decay", "global_batch_size", "effective_N", "total_epoch",
                "total_steps", "total_tokens", "activation", "norm", "ema_decay",
                "ema_methods", "sampling", "augmentation")
        if config.get("task") == "generation":
            keys += ("solver", "sample_steps", "sample_size", "num_samples", "sampling_seed")
        signature = tuple(repr(config.get(key)) for key in keys)
        groups.setdefault((run["group"], signature), []).append(run)
    return groups


def series(run, table, metric, x="step", **filters):
    data = run["tables"].get(table, {})
    if x not in data or metric not in data or any(key not in data for key in filters):
        return np.array([]), np.array([])
    mask = np.isfinite(data[x]) & np.isfinite(data[metric])
    for key, value in filters.items():
        mask &= data[key] == value
    xs, ys = data[x][mask], data[metric][mask]
    # Keep the latest evaluation at a repeated coordinate.
    xs, index = np.unique(xs[::-1], return_index=True)
    return xs, ys[::-1][index]


def mean_curve(runs, table, metric, x="step", **filters):
    rows = [series(run, table, metric, x, **filters) for run in runs]
    if not rows or any(not len(xs) for xs, _ in rows):
        return None
    common = rows[0][0]
    for xs, _ in rows[1:]:
        common = np.intersect1d(common, xs)
    if not len(common):
        return None
    # Replace-one branches sharing a base seed are one statistical cluster.
    seeds = {}
    for run, (xs, ys) in zip(runs, rows):
        seeds.setdefault(run["config"]["seed"], []).append(ys[np.searchsorted(xs, common)])
    values = np.array([np.mean(v, axis=0) for v in seeds.values()])
    sd = values.std(axis=0, ddof=1) if len(values) > 1 else None
    return common, values.mean(axis=0), sd, len(values)


def methods(runs, table, key="method"):
    sets = [set(run["tables"].get(table, {}).get(key, [])) for run in runs]
    return sorted(set.intersection(*sets), key=lambda name: (
        0 if name == "online" else 1 if name.startswith("ema_") else 2,
        float(name[4:]) if name.startswith("ema_") else name,
    )) if sets else []


def best_constant(runs, metric="loss", split="val", x="step", at=None, **filters):
    candidates = {}
    for name in methods(runs, "eval"):
        if not name.startswith("ema_"):
            continue
        curve_data = mean_curve(runs, "eval", metric, x, method=name, split=split, **filters)
        if curve_data is not None:
            candidates[name] = curve_data
    if not candidates:
        return None
    common = next(iter(candidates.values()))[0]
    for curve_data in candidates.values():
        common = np.intersect1d(common, curve_data[0])
    if not len(common) or (at is not None and at not in common):
        return None
    at = common[-1] if at is None else at
    scores = {name: curve_data[1][np.searchsorted(curve_data[0], at)]
              for name, curve_data in candidates.items()}
    name = (max if metric == "top1" else min)(scores, key=scores.get)
    return name, at, scores


def curve(x, y, label=None, **kwargs):
    return dict(x=np.asarray(x), y=np.asarray(y), label=label or "_nolegend_", **kwargs)


def seed_series(x, values, label, **kwargs):
    values = np.asarray(values, float)
    mean = values.mean(axis=0)
    if len(values) > 1:
        sd = values.std(axis=0, ddof=1)
        kwargs.update(low=mean - sd, high=mean + sd)
    return curve(x, mean, label, **kwargs)


def panel(title, xlabel, ylabel, *curves, **kwargs):
    return dict(title=title, xlabel=xlabel, ylabel=ylabel, series=list(curves), **kwargs)


def calibration(N, b):
    # Prefer the training implementation; no second training rule is defined here.
    from tools.ema import calibrated_update_weight
    return calibrated_update_weight(N, b)


def summarize(risks, memories, *, tolerance=0.005):
    """Select a constant EMA by pooled seed mean; never select per-seed or on test data."""
    candidates = sorted(memories, key=lambda name: (memories[name], name))
    if tolerance < 0:
        raise ValueError("Tolerance must be nonnegative")
    primary_name = next((n for n in ("risk_minimax", "regret_minimax") if n in risks), None)
    if not candidates or "online" not in risks or primary_name is None:
        raise ValueError("Need online, risk_minimax/regret_minimax and a complete constant EMA grid")
    if any(k not in risks for k in candidates):
        raise ValueError("Incomplete constant EMA grid")
    mean = np.array([np.mean(risks[k]) for k in candidates])
    best = int(np.argmin(mean))
    good = mean <= mean[best] + tolerance * abs(mean[best])
    near = np.array([memories[k] for k, ok in zip(candidates, good) if ok])
    const = np.asarray(risks[candidates[best]])
    online, ours = np.asarray(risks["online"]), np.asarray(risks[primary_name])
    extra = {}
    if "risk_minimax" in risks:
        r_risk = np.asarray(risks["risk_minimax"])
        extra.update(risk_minimax_regret=r_risk - const, risk_minimax_gain=online - r_risk)
    if "regret_minimax" in risks:
        r_reg = np.asarray(risks["regret_minimax"])
        extra.update(regret_minimax_regret=r_reg - const, regret_minimax_gain=online - r_reg)
    return dict(memory=memories[candidates[best]], low=near.min(), high=near.max(),
                boundary=best in (0, len(candidates) - 1), near_grid=near,
                regret=ours - const, const_gain=online - const, ours_gain=online - ours,
                best_method=candidates[best], **extra)


def scaling_panels(observations, *, title, ylabel="Paired loss regret", footer=None):
    """Figure G5 from case summaries. All observations are supplied by the caller."""
    specs = [
        ("batch", "Batch-size scaling", "Batch size $b$", "Optimal memory (steps)"),
        ("dataset", "Dataset-size scaling", "Dataset size $N$", "Optimal memory (steps)"),
        ("ratio", "Matched $N/b$ cross-check", "$N/b$", "Memory (epochs)"),
        ("absolute", "Absolute LR scaling", "LR multiplier", ylabel),
        ("prefix", "Prefix horizon", "Early-stop epoch", ylabel),
        ("rescheduled", "Rescheduled horizon", "Planned epochs", ylabel),
        ("relative", "Relative LR scaling", "Post-peak LR / peak LR", ylabel),
    ]
    groups = sorted({r["group"] for r in observations})
    regret_rows = [r for r in observations if r["family"] in ("absolute", "prefix", "rescheduled", "relative")]
    max_regret = max((float(np.max(np.abs(r["regret"]))) for r in regret_rows), default=1.0)
    use_milli = 0.0 < max_regret < 0.05
    regret_scale = 1e3 if use_milli else 1.0
    regret_ylabel = f"{ylabel} ($\\times 10^{{-3}}$)" if use_milli else ylabel

    panels = []
    for family, name, xlabel, yl in specs:
        is_mem = family in ("batch", "dataset", "ratio")
        p = panel(
            name, xlabel, yl if is_mem else regret_ylabel,
            xscale="log", yscale="log" if is_mem else "linear",
            zero=not is_mem, local_legend=True, legend_fontsize=6.5,
        )
        all_mu, all_lo, all_hi = [], [], []
        for j, group in enumerate(groups):
            rows = sorted([r for r in observations if r["family"] == family and r["group"] == group],
                          key=lambda r: (r["x"], r.get("N", 0), r.get("b", 0)))
            if not rows:
                continue
            x = np.array([r["x"] for r in rows], float)
            g_color = COLORS["navy"] if len(groups) == 1 else palette()[j % 6]

            if is_mem:
                unit = np.array([r["b"] / r["N"] if family == "ratio" else 1.0 for r in rows])
                h = np.array([r["memory"] for r in rows], float) * unit
                lo = np.array([r["low"] for r in rows], float) * unit
                hi = np.array([r["high"] for r in rows], float) * unit
                theory = np.array([r["theory"] for r in rows], float) * unit
                one_ep = np.array([1.0 / (-np.expm1(-r["b"] / r["N"])) for r in rows], float) * unit

                if family == "ratio":
                    # Jitter repeated N/b coordinates slightly so matched (N, b) pairs are distinct.
                    counts = defaultdict(list)
                    for idx_r, xv in enumerate(x):
                        counts[xv].append(idx_r)
                    x_plot = x.copy()
                    for xv, idxs in counts.items():
                        if len(idxs) > 1:
                            offsets = np.linspace(-0.045, 0.045, len(idxs))
                            for idx_r, off in zip(idxs, offsets):
                                x_plot[idx_r] = xv * (1.0 + off)
                    p["series"].append(curve(
                        x_plot, h,
                        r"Empirical $H^\star$ (pairs)" if len(groups) == 1 else f"{group} $H^\\star$",
                        color=g_color, marker="o", ms=4.5, ls="none",
                        low=lo, high=hi, errorbar=True, zorder=5,
                    ))
                    ux, uidx = np.unique(x, return_index=True)
                    p["series"].append(curve(
                        ux, theory[uidx], r"Calibrated $H_\infty$",
                        color=COLORS["amber"], ls="--", lw=1.7, zorder=4,
                    ))
                    p["series"].append(curve(
                        ux, one_ep[uidx], "One epoch",
                        color=COLORS["slate"], ls=":", lw=1.3, zorder=3,
                    ))
                    if all(r.get("reference_scaled") is not None for r in rows):
                        ref_s = np.array([r["reference_scaled"] for r in rows], float) * unit
                        p["series"].append(curve(
                            ux, ref_s[uidx], "Ref.-scaled",
                            color=COLORS["gold"], ls="-.", lw=1.3, zorder=3,
                        ))
                    p["xlim"] = (float(ux.min()) * 0.72, float(ux.max()) * 1.38)
                    p["legend_loc"] = "lower right"
                else:
                    p["series"].append(curve(
                        x, h,
                        r"Empirical $H^\star$ ($\pm B_\varepsilon$)" if len(groups) == 1 else f"{group} $H^\\star$",
                        color=g_color, marker="o", ms=4.2, lw=2.0,
                        low=lo, high=hi, band_alpha=0.18, zorder=5,
                    ))
                    p["series"].append(curve(
                        x, theory, r"Calibrated $H_\infty$",
                        color=COLORS["amber"], ls="--", lw=1.7, zorder=4,
                    ))
                    p["series"].append(curve(
                        x, one_ep, "One epoch",
                        color=COLORS["slate"], ls=":", lw=1.3, zorder=3,
                    ))
                    if all(r.get("reference_scaled") is not None for r in rows):
                        ref_s = np.array([r["reference_scaled"] for r in rows], float) * unit
                        p["series"].append(curve(
                            x, ref_s, "Ref.-scaled",
                            color=COLORS["gold"], ls="-.", lw=1.3, zorder=3,
                        ))
                    if len(x) >= 3 and j == 0:
                        if family == "batch":
                            x0, x1 = float(x[1]), float(x[3]) if len(x) > 3 else float(x[-1])
                            y0 = float(theory[1]) * 0.48
                            p.setdefault("slope_triangles", []).append(
                                dict(x0=x0, y0=y0, x1=x1, slope=-1.0, label="slope = -1", above=False)
                            )
                            p["legend_loc"] = "lower left"
                        else:
                            x0, x1 = float(x[1]), float(x[3]) if len(x) > 3 else float(x[-1])
                            y0 = float(theory[1]) * 1.55
                            p.setdefault("slope_triangles", []).append(
                                dict(x0=x0, y0=y0, x1=x1, slope=1.0, label="slope = +1", above=True)
                            )
                            p["legend_loc"] = "lower right"
                if any(r["boundary"] for r in rows):
                    mask = np.array([r["boundary"] for r in rows])
                    p["series"].append(curve(
                        x[mask], h[mask], "Grid endpoint",
                        color=COLORS["crimson"], marker="x", ls="none", ms=5.5, zorder=6,
                    ))
            elif family == "rescheduled":
                sched_colors = [COLORS["navy"], COLORS["purple"], COLORS["teal"]]
                for k, schedule in enumerate(sorted({r.get("schedule", "cosine") for r in rows})):
                    rr = [r for r in rows if r.get("schedule", "cosine") == schedule]
                    mu = np.array([np.mean(r["regret"]) for r in rr]) * regret_scale
                    sd = np.array([np.std(r["regret"], ddof=1) if len(r["regret"]) > 1 else 0.0 for r in rr]) * regret_scale
                    all_mu.extend(mu); all_lo.extend(mu - sd); all_hi.extend(mu + sd)
                    p["series"].append(curve(
                        [r["x"] for r in rr], mu,
                        f"Ours ({schedule})" if len(groups) == 1 else f"{group} / {schedule}",
                        color=sched_colors[k % len(sched_colors)] if len(groups) == 1 else g_color,
                        ls="-" if k == 0 else "--", marker="o" if k == 0 else "s",
                        lw=2.0 if k == 0 else 1.7, low=mu - sd, high=mu + sd,
                        band_alpha=0.16 if k == 0 else 0.10, zorder=5 - k,
                    ))
                p["legend_loc"] = "upper right"
            else:
                mu = np.array([np.mean(r["regret"]) for r in rows]) * regret_scale
                sd = np.array([np.std(r["regret"], ddof=1) if len(r["regret"]) > 1 else 0.0 for r in rows]) * regret_scale
                all_mu.extend(mu); all_lo.extend(mu - sd); all_hi.extend(mu + sd)
                p["series"].append(curve(
                    x, mu, "Risk-Minimax" if len(groups) == 1 else group,
                    color=COLORS["navy"] if len(groups) == 1 else g_color,
                    marker="o", lw=2.0, low=mu - sd, high=mu + sd, band_alpha=0.16, zorder=5,
                ))
                if len(groups) == 1 and all("regret_minimax_regret" in r for r in rows):
                    mu_r = np.array([np.mean(r["regret_minimax_regret"]) for r in rows]) * regret_scale
                    sd_r = np.array([np.std(r["regret_minimax_regret"], ddof=1) if len(r["regret_minimax_regret"]) > 1 else 0.0 for r in rows]) * regret_scale
                    all_mu.extend(mu_r); all_lo.extend(mu_r - sd_r); all_hi.extend(mu_r + sd_r)
                    p["series"].append(curve(
                        x, mu_r, "Regret-Minimax",
                        color=COLORS["crimson"], ls="--", marker="d", lw=1.9,
                        low=mu_r - sd_r, high=mu_r + sd_r, band_alpha=0.12, zorder=5,
                    ))
                p["legend_loc"] = "upper right" if family in ("prefix", "absolute") else "lower right"

        if not is_mem and all_mu:
            lo_val = min(float(np.min(all_lo)), 0.0)
            hi_val = max(float(np.max(all_hi)), 0.0)
            span = hi_val - lo_val
            if family == "absolute" and span < (0.05 if use_milli else 5e-5):
                # Prevent tiny 1e-7 numerical noise from visually blowing up panel (d).
                pad = 0.08 if use_milli else 8e-5
                p["ylim"] = (-pad, pad)
                p["badge"] = dict(text=f"LR-invariant (|regret| < {max(abs(lo_val), abs(hi_val)) / regret_scale:.1e})",
                                  x=0.96, y=0.14, ha="right", va="bottom", color=COLORS["teal"],
                                  facecolor="#EAF7F2", edgecolor="#A3D9C9")
            else:
                pad_lo = max(span * 0.14, 0.02 if use_milli else 1e-5)
                pad_hi = max(span * 0.22, 0.03 if use_milli else 2e-5)
                p["ylim"] = (lo_val - pad_lo, hi_val + pad_hi)
            y_min_plot = p["ylim"][0]
            if y_min_plot < 0:
                p.setdefault("hspans", []).append(dict(ymin=y_min_plot, ymax=0.0, color=COLORS["teal"], alpha=0.055))
            if family == "relative" and min(all_mu) < 0:
                p.setdefault("annotations", []).append(dict(
                    x=0.05, y=0.14, text=r"Ours beats best Const.$^\star$ (< 0)",
                    color=COLORS["teal"], fontsize=6.9, axes_coords=True, ha="left", va="bottom",
                ))

        ticks = sorted({float(r["x"]) for r in observations if r["family"] == family})
        if 0 < len(ticks) <= 8:
            p.update(xticks=ticks, xticklabels=[f"{v:g}" for v in ticks])
        panels.append(p)

    # Panel (h): Cross-setting oracle regret with adaptive axes (no giant empty negative x-half)
    p_h = panel(
        "Cross-setting oracle regret",
        r"Const.$^\star$ gain ($\times 10^{-3}$)" if use_milli else r"Const.$^\star$ gain",
        r"Ours gain ($\times 10^{-3}$)" if use_milli else "Ours gain",
        equality=bool(observations), square_equality=False, shade_above_eq=True,
        equality_label="Parity (Ours = Const.$^\\star$)",
        local_legend=True, legend_loc="lower right", legend_fontsize=6.4,
    )
    all_cg, all_og = [], []
    if len(groups) == 1 and observations:
        # Color points by experiment family for clear diagnostic structure.
        fam_groups = [
            ("Scaling (b, N, N/b)", ("batch", "dataset", "ratio"), COLORS["navy"], "o"),
            ("LR / Schedule", ("absolute", "relative", "rescheduled"), COLORS["teal"], "s"),
            ("Early-stop prefix", ("prefix",), COLORS["amber"], "^"),
        ]
        seen = set()
        for label_f, fams, col_f, mk_f in fam_groups:
            xs_f, ys_f = [], []
            for r in observations:
                if r["family"] in fams and r["id"] not in seen:
                    seen.add(r["id"])
                    xs_f.append(float(np.mean(r["const_gain"])) * regret_scale)
                    ys_f.append(float(np.mean(r["ours_gain"])) * regret_scale)
            if xs_f:
                all_cg.extend(xs_f); all_og.extend(ys_f)
                p_h["series"].append(curve(xs_f, ys_f, label_f, color=col_f, kind="scatter", marker=mk_f, size=34, zorder=5))
    else:
        for j, group in enumerate(groups):
            rows = [r for r in observations if r["group"] == group]
            unique = {r["id"]: r for r in rows}
            xs_g = [float(np.mean(r["const_gain"])) * regret_scale for r in unique.values()]
            ys_g = [float(np.mean(r["ours_gain"])) * regret_scale for r in unique.values()]
            all_cg.extend(xs_g); all_og.extend(ys_g)
            p_h["series"].append(curve(xs_g, ys_g, group, color=palette()[j % 6], kind="scatter", size=34, zorder=5))

    if all_cg and all_og:
        x_lo = min(0.0, min(all_cg))
        x_hi = max(all_cg)
        x_pad = max((x_hi - x_lo) * 0.12, 0.15 if use_milli else 1e-4)
        y_lo = min(min(all_og), x_lo)
        y_hi = max(max(all_og), x_hi)
        y_pad = max((y_hi - y_lo) * 0.12, 0.15 if use_milli else 1e-4)
        p_h["xlim"] = (x_lo - x_pad * 0.4, x_hi + x_pad)
        p_h["ylim"] = (y_lo - y_pad, y_hi + y_pad)
        p_h.setdefault("annotations", []).append(dict(
            x=0.06, y=0.90, text="Ours > Const.$^\\star$",
            color=COLORS["teal"], fontsize=6.9, axes_coords=True, ha="left", va="top",
        ))
    panels.append(p_h)

    return dict(
        title=title, shape=(2, 4), panels=panels, shared_legend=False,
        footer=footer or "Shaded bands / error bars: near-optimal range $B_\\varepsilon$ (a–c); paired mean ± 1 SD across seeds (d–g).",
    )


def _scores(run, epoch, split, metric):
    table = run["tables"].get("eval", {})
    if not {"epoch", "step", "method", "split", metric} <= table.keys():
        return {}
    mask = (table["epoch"] == epoch) & (table["split"] == split)
    if not mask.any():
        return {}
    # Evaluation may also occur inside an epoch. Use its latest saved step.
    mask &= table["step"] == table["step"][mask].max()
    result = {}
    for name, value in zip(table["method"][mask], table[metric][mask]):
        if np.isfinite(value):
            result[str(name)] = float(value)
    return result


def _observation(runs, epoch, *, split, metric, tolerance):
    cfg = runs[0]["config"]
    seeds = [r["config"]["seed"] for r in runs]
    if len(set(seeds)) != len(seeds):
        raise ValueError("Duplicate seeds in a scaling case")
    def signature(config):
        ignore = {"seed", "logdir", "timestamp", "resume", "run_name", "rank", "local_rank",
                  "device", "fork_checkpoint", "checkpoint_key"}
        values = {k: v for k, v in config.items() if k not in ignore}
        values["protocol"] = {k: v for k, v in config.get("protocol", {}).items() if k != "source_run"}
        return yaml.safe_dump(values, sort_keys=True)
    if len(group_runs(runs)) != 1 or len({signature(r["config"]) for r in runs}) != 1:
        raise ValueError("Mixed configurations in a scaling case")
    scores = [_scores(r, epoch, split, metric) for r in runs]
    names = set.intersection(*(set(s) for s in scores))
    if "online" not in names or not ({"risk_minimax", "regret_minimax"} & names):
        return None
    memories = {}
    for name in names:
        if name.startswith("ema_"):
            beta = float(name[4:])
            if 0 <= beta < 1:
                memories[name] = 1 / (1 - beta)
    if not memories:
        return None
    for beta in cfg.get("ema_decay", []):
        if not any(np.isclose(1 - 1 / h, beta, rtol=0, atol=1e-12) for h in memories.values()):
            return None
    N, b = cfg["effective_N"], cfg["global_batch_size"]
    theory = 1 / calibration(N, b)
    if "calibrated_constant" in names:
        memories["calibrated_constant"] = theory
    elif "calibrated_constant" in cfg.get("ema_methods", []) or cfg.get("protocol", {}).get("ema", {}).get("include_calibrated_decay"):
        return None
    # All reported regret/gain comparisons use the same validation-selected constant.
    risks = {name: np.array([s[name] for s in scores]) for name in names}
    result = summarize(risks, memories, tolerance=tolerance)
    return dict(result, N=N, b=b, theory=theory, group=f'{cfg["dataset"]} / {cfg["model"]}',
                id=f'{runs[0]["group"]}:{epoch}', risks=risks)


def _scaling_groups(root, dataset, model, min_seeds):
    root = Path(root)
    source = "mnist_scaling" if dataset == "mnist" else "cifar_scaling"
    directory = root / source if (root / source).is_dir() else root
    groups = defaultdict(list)
    for run in load_runs(directory, dataset=dataset, model=model):
        cfg = run["config"]
        if cfg.get("relative_lr_fork"):
            continue
        case = str(cfg.get("case") or "").split("/")[0]
        if re.fullmatch(r"reference|[bn]\d+|ratio_\d+_\d+|lr[\d.]+x|(?:cosine|multistep)_\d+", case):
            groups[case].append(run)
    return {k: v for k, v in groups.items() if len({r["config"]["seed"] for r in v}) >= min_seeds}


def load_scaling_observations(root, *, dataset, model, split="val", metric="loss",
                              tolerance=None, min_seeds=3, relative_root=None):
    """Read completed cases and actual fork records from the configured sweep."""
    groups = _scaling_groups(root, dataset, model, min_seeds)
    observations = []
    ref = groups.get("reference", [])
    ref_lr = ref[0]["config"]["lr"] if ref else None
    def observe(runs, epoch):
        cfg = runs[0]["config"]
        eps = tolerance if tolerance is not None else cfg.get("protocol", {}).get("selection", {}).get("near_optimal_tolerance", 0.005)
        return _observation(runs, epoch, split=split, metric=metric, tolerance=eps)
    for case, runs in groups.items():
        cfg = runs[0]["config"]
        T = cfg.get("total_epoch")
        if T is None:
            continue
        obs = observe(runs, T)
        if obs is None:
            continue
        def add(family, x, o=obs, **extra):
            observations.append(dict(o, family=family, x=x, **extra))
        if case == "reference" or re.fullmatch(r"b\d+", case):
            add("batch", obs["b"])
        if case == "reference" or re.fullmatch(r"n\d+", case):
            add("dataset", obs["N"])
        if case == "reference" or case.startswith("ratio_"):
            add("ratio", obs["N"] / obs["b"])
        if ref_lr and (case == "reference" or re.fullmatch(r"lr[\d.]+x", case)):
            add("absolute", cfg["lr"] / ref_lr)
        if case.startswith(("cosine_", "multistep_")):
            add("rescheduled", T, schedule=cfg["scheduler"])
        if case == "reference":
            for epoch in cfg.get("protocol", {}).get("prefix_eval_epochs", []):
                prefix = observe(runs, epoch)
                if prefix is not None:
                    add("prefix", epoch, prefix)
    # Forks preserve their source checkpoint, optimizer, EMA and RNG states.
    root = Path(root)
    fork_root = Path(relative_root) if relative_root is not None else (
        root.parent / "relative_lr" if root.name in ("mnist_scaling", "cifar_scaling")
        else root / "relative_lr")
    forks = defaultdict(list)
    if fork_root.is_dir():
        for run in load_runs(fork_root, dataset=dataset, model=model):
            cfg = run["config"]
            protocol = cfg.get("protocol", {})
            ratio = protocol.get("lr_ratio")
            if cfg.get("relative_lr_fork") and ratio is not None:
                forks[float(ratio)].append(run)
    for ratio, runs in sorted(forks.items()):
        if len({r["config"]["seed"] for r in runs}) < min_seeds:
            continue
        obs = observe(runs, runs[0]["config"]["total_epoch"])
        if obs is not None:
            observations.append(dict(obs, family="relative", x=ratio))
    if 1.0 not in forks and ref and forks and all(
        r["config"].get("protocol", {}).get("reuse_ratio_one") for group in forks.values() for r in group
    ):
        # Reuse ratio=1 only when the saved branch provenance matches this source.
        by_seed = {r["config"]["seed"]: r for r in ref}
        branch_runs = [r for group in forks.values() for r in group]
        matched = all(
            r["config"]["seed"] in by_seed
            and Path(r["config"]["protocol"].get("source_run", "")).parts[-3:] ==
                by_seed[r["config"]["seed"]]["path"].parts[-3:]
            and r["config"]["total_epoch"] == by_seed[r["config"]["seed"]]["config"]["total_epoch"]
            for r in branch_runs
        )
        if matched:
            obs = observe(ref, ref[0]["config"]["total_epoch"])
            if obs is not None:
                observations.append(dict(obs, family="relative", x=1.0))
    return observations


def load_scaling(root, *, settings=(("mnist", "mlp"), ("cifar100", "resnet18")),
                 split="val", metric="loss", tolerance=None, min_seeds=None, relative_root=None):
    if split != "val" or metric != "loss":
        raise ValueError("G5 selects constant EMA using validation NLL (eval.loss)")
    observations = []
    for dataset, model in settings:
        required = (5 if dataset == "mnist" else 3) if min_seeds is None else min_seeds
        observations.extend(load_scaling_observations(root, dataset=dataset, model=model,
            split=split, metric=metric, tolerance=tolerance, min_seeds=required, relative_root=relative_root))
    return scaling_panels(observations, title="Figure G5 | Empirical EMA scaling laws",
                          ylabel="Paired validation NLL regret",
                          footer="Measured logs. Shaded bands: near-optimal range $B_\\varepsilon$ (a–c); paired mean ± 1 SD across seeds (d–g).")


def load_ablation(root, *, dataset, model, split="val", metric="loss", min_seeds=3):
    """Read Figure 6 comparisons available in measured evaluation and EMA tables."""
    if split != "val" or metric != "loss":
        raise ValueError("G6 uses validation NLL (eval.loss)")
    groups = _scaling_groups(root, dataset, model, min_seeds)
    p = [
        panel("Minimax variants (Alg. 1)", "Schedule", "Paired regret", zero=True, local_legend=True),
        panel("Effective-time transition", "Step", r"Update weight $\delta_t$", yscale="log", local_legend=True),
        panel("Dual-branch & LR ablation", "Method", "Paired regret", zero=True, local_legend=True),
        panel("Calibration ablation", "$N/b$", "Paired regret", xscale="log", zero=True, local_legend=True),
        panel("Dynamic baselines: Cosine", "Epoch", metric.capitalize(), local_legend=True),
        panel("Dynamic baselines: MultiStep", "Epoch", metric.capitalize(), local_legend=True),
    ]
    ref = groups.get("reference", [])
    if ref:
        cfg = ref[0]["config"]
        T = cfg.get("total_epoch")
        o = _observation(ref, T, split=split, metric=metric, tolerance=0.005) if T else None
        if o:
            risks = o["risks"]
            best = risks[o["best_method"]]
            ab_methods = [("risk_minimax", "Risk-Min."), ("regret_minimax", "Regret-Min."),
                          ("averaging_only", "Avg."), ("calibration_only", "Calib."),
                          ("calibrated_constant", "Const."), ("no_lr_scaling", "No LR")]
            ab_methods = [(n, l) for n, l in ab_methods if n in risks]
            if ab_methods:
                x = np.arange(len(ab_methods))
                p[2].update(xticks=x, xticklabels=[l for n, l in ab_methods])
                p[2]["series"].append(seed_series(x, np.array([risks[n] - best for n, l in ab_methods]).T,
                                                  "Paired regret", color=COLORS["navy"], marker="o",
                                                  ls="none", errorbar=True))
        # Reconstruct both branches only at logged steps with the actual optimizer LR.
        run = sorted(ref, key=lambda r: r["config"]["seed"])[0]
        t = run["tables"].get("ema", {})
        train = run["tables"].get("train", {})
        if {"step", "method", "beta"} <= t.keys():
            for method_name, label, col in (
                ("risk_minimax", "Recorded Risk-Minimax", COLORS["navy"]),
                ("regret_minimax", "Recorded Regret-Minimax", COLORS["crimson"]),
            ):
                mask = (t["method"] == method_name) & (t["beta"] < 1) & np.isfinite(t["beta"])
                if not mask.any():
                    continue
                steps, rate = t["step"][mask], 1 - t["beta"][mask]
                p[1]["series"].append(curve(steps, rate, label, color=col, ls="--", lw=2.0, zorder=5))
                if method_name == "risk_minimax" and {"clock", "lr_max"} <= t.keys() and {"step", "lr", "successful"} <= train.keys():
                    lrs = {step: lr for step, lr, ok in zip(train["step"], train["lr"], train["successful"]) if ok}
                    lr = np.array([lrs.get(step, np.nan) for step in steps])
                    peak, clock = t["lr_max"][mask], t["clock"][mask]
                    valid = np.isfinite(lr) & (lr > 0) & (peak > 0) & (clock > 0)
                    if valid.any():
                        a = np.sqrt(lr[valid] / peak[valid])
                        early = a / clock[valid]
                        delta = calibration(cfg["effective_N"], cfg["global_batch_size"])
                        late = (a / clock[valid]) * np.sqrt(delta * clock[valid])
                        if np.allclose(np.minimum(1.0, np.maximum(early, late)), rate[valid], rtol=1e-6, atol=1e-12):
                            p[1]["series"].extend([
                                curve(steps[valid], np.minimum(1.0, early), "Averaging branch", color=COLORS["teal"], lw=1.6),
                                curve(steps[valid], np.minimum(1.0, late), "Calibration branch", color=COLORS["amber"], lw=1.6),
                            ])
                p[1]["note"] = f'Seed {run["config"]["seed"]}; logged steps'

    rows = []
    for case, runs in groups.items():
        if not (case == "reference" or case.startswith("ratio_") or re.fullmatch(r"[bn]\d+", case)):
            continue
        T = runs[0]["config"].get("total_epoch")
        o = _observation(runs, T, split=split, metric=metric, tolerance=0.005) if T else None
        if o:
            rows.append(o)
    rows.sort(key=lambda o: o["N"] / o["b"])
    calib_styles = [
        ("risk_minimax", "Risk-Minimax", COLORS["navy"], "o"),
        ("regret_minimax", "Regret-Minimax", COLORS["crimson"], "d"),
        ("one_epoch_calibration", "One epoch", COLORS["slate"], "^"),
        ("calibrated_constant", "Calib. const.", COLORS["amber"], "s"),
    ]
    for n, label, col, mk in calib_styles:
        rr = [o for o in rows if n in o["risks"]]
        if rr:
            v = [o["risks"][n] - o["risks"][o["best_method"]] for o in rr]
            mu = np.array([np.mean(x) for x in v])
            sd = np.array([np.std(x, ddof=1) if len(x) > 1 else 0.0 for x in v])
            p[3]["series"].append(curve([o["N"] / o["b"] for o in rr], mu, label,
                                        color=col, marker=mk, ls="none",
                                        low=mu - sd, high=mu + sd, errorbar=True))

    sched_labels = []
    mm_series_data = {m: [] for m in ("risk_minimax", "regret_minimax")}
    for i, schedule in enumerate(("cosine", "multistep"), 4):
        candidates = [(int(k.split("_")[-1]), v) for k, v in groups.items() if k.startswith(schedule + "_")]
        if not candidates:
            continue
        T, runs = max(candidates, key=lambda x: x[0])
        o = _observation(runs, T, split=split, metric=metric, tolerance=0.005)
        if not o:
            continue
        risks = o["risks"]
        best = risks[o["best_method"]]
        sched_labels.append(f"{schedule.capitalize()} ({T} ep)")
        for m in ("risk_minimax", "regret_minimax"):
            mm_series_data[m].append(risks[m] - best if m in risks else None)
        dyn_specs = [
            ("online", "Online", COLORS["slate"], "--", 1.3, 0.07),
            (o["best_method"], r"Const.$^\star$", COLORS["amber"], "-", 1.7, 0.12),
            ("risk_minimax", "Risk-Minimax", COLORS["navy"], "-", 2.2, 0.16),
            ("regret_minimax", "Regret-Minimax", COLORS["crimson"], "--", 2.0, 0.14),
            ("warmup_ema", "Warmup EMA", COLORS["teal"], "-.", 1.5, 0.08),
            ("power_ema", "Power EMA", COLORS["purple"], ":", 1.5, 0.08),
            ("bema", "BEMA", COLORS["gold"], "-.", 1.5, 0.08),
        ]
        common = set.intersection(*(set(r["tables"].get("eval", {}).get("epoch", [])) for r in runs))
        epochs = sorted(common)
        for name, label, col, ls, lw, ba in dyn_specs:
            x, vals = [], []
            for ep in epochs:
                scores = [_scores(r, ep, split, metric) for r in runs]
                if all(name in s for s in scores):
                    x.append(ep)
                    vals.append([s[name] for s in scores])
            if x:
                p[i]["series"].append(seed_series(x, np.array(vals).T, label,
                                                  color=col, ls=ls, lw=lw, marker="o", band_alpha=ba))
    if sched_labels:
        xs = np.arange(len(sched_labels))
        p[0].update(xticks=xs, xticklabels=sched_labels)
        for m, lbl, col, mk in (
            ("risk_minimax", "Risk-Minimax", COLORS["navy"], "o"),
            ("regret_minimax", "Regret-Minimax", COLORS["crimson"], "d"),
        ):
            vals_m = mm_series_data[m]
            if all(v is not None for v in vals_m):
                p[0]["series"].append(seed_series(xs, np.array(vals_m).T, lbl,
                                                  color=col, marker=mk, ls="none", errorbar=True))

    return dict(title="Figure G6 | Measured Algorithm 1 ablations", shape=(2, 3), panels=p, shared_legend=False,
                footer="Measured logs only; shaded bands / error bars show mean ± 1 SD across seeds.")
