""" Spectrum utilities. """

from .common import (
    COLORS,
    THEORY,
    mean_curve,
)
from collections import Counter
import numpy as np
import zipfile
import matplotlib.pyplot as plt
from .data import npz_data, npz_path
from .plot_io import scalar_history_stats, spectral_endpoints
from experiments import config
from .figures import panel_grid

def load_trace_record(record, beta=0.99, *, reports, errors):
    path = npz_path(record)
    if str(path) in errors:
        return None
    try:
        trace, _, meta = npz_data(record)
    except (ValueError, KeyError, TypeError, OSError, EOFError, zipfile.BadZipFile) as e:
        errors[str(path)] = str(e)
        print('Unavailable:', path, e)
        return None
    if not np.all(trace['beta'] == beta):
        raise ValueError('Unexpected trace beta')
    u, lag = (trace['update_norm'], trace['lag_norm'])
    b = np.full(len(u), beta)
    U, c, E = scalar_history_stats(u, lag, b)
    ratio = np.divide(lag, U, out=np.full_like(lag, np.nan), where=U > 0)
    direction = np.divide(2 * c, E, out=np.full_like(c, np.nan), where=E > 0)
    lo = 1 / (1 + np.sqrt(beta)) ** 2
    hi = 1 / (1 - np.sqrt(beta)) ** 2
    tol = 1e-09 + 1e-06 * np.maximum(lag, U)
    spec_tol = 1e-09 + 1e-06 * np.maximum(2 * c, hi * E)
    reports[str(path)] = dict(steps=len(u), tracking_violations=int(np.sum(lag > U + tol)), spectral_violations=int(np.sum((2 * c < lo * E - spec_tol) | (2 * c > hi * E + spec_tol))), actual_updates_per_epoch=dict(Counter(map(int, trace['epoch']))), max_potential_difference=float(np.max(np.abs(c - trace['historical']))), max_contraction_residual=float(np.max(np.abs(trace['recurrence_residual']))))
    return np.stack([u, ratio, c, direction])


def constant_spectral_endpoints(beta, step):
    return spectral_endpoints(np.full(int(step), float(beta)))


def spectral_observations(records, group=None):
    observations = {}
    groups = []
    for name, d in config.DESIGNS.items():
        if d['kind'] == 'optimizer' and d['workload'] in config.TRACE_ANCHORS:
            groups.append((name, config.workload_label(d['workload']), d['items']))
    groups.append(('cross_architecture', 'ResNet / ViT / GPT2', [(config.workload_label(w), config.BASE_CASES[w]) for w in config.CROSS_TRACE_WORKLOADS]))
    beta = 0.99
    for name, description, items in groups:
        if group is not None and name != group:
            continue
        series = []
        for label, cid in items:
            if cid not in records['CASE_DATA']:
                continue
            rows = []
            for r in records['CASE_DATA'][cid]['runs']:
                try:
                    cache = records.setdefault("trace_values", {})
                    path = npz_path(r)
                    key = (str(path), beta, path.stat().st_mtime_ns, path.stat().st_size)
                    if key not in cache:
                        records.setdefault("trace_errors", {}).pop(str(path), None)
                        value = load_trace_record(r, beta, reports=records.setdefault("trace_reports", {}), errors=records.setdefault("trace_errors", {}))
                        if value is not None:
                            cache[key] = value
                    v = cache.get(key)
                except (ValueError, KeyError, OSError) as exc:
                    print('Invalid trace:', r['path'], exc)
                    v = None
                if v is None:
                    break
                rows.append((r, v))
            if len(rows) == len(config.PAPER_SEEDS):
                series.append((label, rows))
        if len(series) != len(items):
            print('Waiting for all matched three-seed series:', name)
            continue
        T = min((v.shape[1] for _, rows in series for _, v in rows))
        steps = np.unique(np.geomspace(1, T, min(T, 250)).astype(int))
        keep = np.ones(len(steps), bool)
        for _, rows in series:
            for _, v in rows:
                keep &= np.isfinite(v[:, steps - 1]).all(0)
        steps = steps[keep]
        if len(steps) < 3:
            continue
        endpoints = np.array([constant_spectral_endpoints(beta, int(t)) for t in steps])
        lower, upper = endpoints.T
        values = {}
        for label, rows in series:
            values[label] = np.array([v[:, steps - 1] for _, v in rows])
            for r, v in rows:
                dispersion = v[3, steps - 1]
                tol_lo = 1e-06 * np.maximum(np.abs(dispersion), lower) + 1e-09
                tol_hi = 1e-06 * np.maximum(np.abs(dispersion), upper) + 1e-09
                key = str(npz_path(r))
                records["trace_reports"][key].update(exact_spectral_checks=len(steps), exact_spectral_violations=int(np.sum((dispersion < lower - tol_lo) | (dispersion > upper + tol_hi))), max_c1_upper_tightness=float(np.max(dispersion / upper)), exact_checked_through=int(steps[-1]))
        observations[name] = dict(steps=steps, values=values, beta=beta, upper=upper, description="REAL GLOBAL SCALARS | " + description)
    return observations


def plot_dynamics(observations, *, raw=False):
    steps = observations["steps"]
    beta = observations["beta"]
    upper = observations["upper"]
    description = observations["description"]
    fig, axs = panel_grid(4)
    for j, (label, values) in enumerate(observations["values"].items()):
        a = values.copy()
        if not raw:
            a[:, 3, :] /= upper[None, :]
        for k, ax in enumerate(axs):
            mean_curve(ax, steps, a[:, k], positive=bool(k in (0, 2, 3) and np.all(a[:, k].mean(0) > 0)), limits=(0, np.inf), color=COLORS[j % len(COLORS)], label=label)
    axs[1].axhline(1, color=THEORY, ls='--', label='B.1 upper')
    if raw:
        axs[3].axhline(1 / (1 + np.sqrt(beta)) ** 2, color=THEORY, ls='--', label='C.1 lower')
        axs[3].axhline(1 / (1 - np.sqrt(beta)) ** 2, color=THEORY, ls=':', label='C.1 upper')
    else:
        axs[3].axhline(1, color=THEORY, ls='--', label='C.1 exact upper')
    for k, (ax, title, y) in enumerate(zip(axs, ['Actual updates', 'Tracking tightness', 'Historical potential', 'Directional dispersion' if raw else 'C.1 upper-bound tightness'], ['Update L2 norm', 'Lag / retained bound', '$c_t$', '$2c_t/(\\lambda_{\\max}(M_t)E_t)$'])):
        if raw and k == 3:
            y = '$2c_t/E_t$'
        ax.set(xscale='log', xlabel='Successful optimizer step', ylabel=y, title=f'({chr(97 + k)}) {title}')
        if k in (0, 2, 3):
            if all((np.all(r['mean'] > 0) for r in getattr(ax, "seed_results", []))):
                ax.set_yscale('log')
        ax.legend(ncol=2, fontsize=7.5)
    fig.suptitle(f"{description} | beta={beta:g}")
    return fig


def plot_real_scalar_dynamics(records, group=None, *, raw=False):
    return {
        "real_scalar_" + name + ("_exact" if name == "optimizer_lenet" and not raw else ""):
            plot_dynamics(obs, raw=raw)
        for name, obs in spectral_observations(records, group).items()
    }


def plot_real_schedule_comparison(records):
    cid = config.BASE_CASES[config.ANCHOR]
    if cid not in records['CASE_DATA']:
        print('Real EMA schedule comparison awaits the LeNet baseline.')
        return
    d = records['CASE_DATA'][cid]
    epochs = d['epochs']
    fixed_index = 1 + list(d['betas']).index(0.99)
    curves = []
    for r in d['runs']:
        path = npz_path(r)
        try:
            _, schedule, _ = npz_data(r)
            if not schedule or not np.array_equal(schedule['schedule_epoch'], epochs):
                raise ValueError('Missing schedule or mismatched evaluation epochs')
            a = np.stack([schedule['schedule_linear_top1'], schedule['schedule_cosine_top1']])
        except (ValueError, KeyError, OSError, TypeError, EOFError, zipfile.BadZipFile) as exc:
            print('Real schedule comparison unavailable:', path, exc)
            return
        curves.append(a)
    if len(curves) != len(config.PAPER_SEEDS):
        return
    curves = np.array(curves)
    fig, ax = plt.subplots(figsize=(7.1, 4.5), layout='constrained')
    mean_curve(ax, epochs, d['values'][:, :, 0], limits=(0, 100), color=THEORY, ls='--', label='Online')
    mean_curve(ax, epochs, d['values'][:, :, fixed_index], limits=(0, 100), color=COLORS[0], label='Constant 0.99')
    for j, label in enumerate(['Linear ramp', 'Cosine ramp']):
        mean_curve(ax, epochs, curves[:, j, :], limits=(0, 100), color=COLORS[j + 1], label=label)
    ax.set(xlabel='Evaluated epoch', ylabel='Test Top-1 (%)', title='Actual performance under deterministic EMA schedules')
    ax.legend(ncol=2, fontsize=8)
    fig.suptitle('REAL LOGS | LeNet / MNIST | shared AdamW trajectory')
    return fig
