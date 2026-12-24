""" Performance utilities. """

from .common import COLORS, THEORY, mean_curve
from .plot_io import METRIC_SPEC, _fingerprint, plot_trajectory_panel
from .data import case_matches, read_cfg_result
from collections import defaultdict
import math
import numpy as np
from experiments import config
from .figures import chunks, panel_grid

def plot_trajectories(data, title, name, *, panel_titles=None, figsize=None):
    fig, axs = panel_grid(len(data))
    if figsize is not None:
        fig.set_size_inches(*figsize)
    for j, (ax, d) in enumerate(zip(axs, data)):
        if panel_titles is None:
            f = d["case"]["flags"]
            label = config.workload_label(d["case"]["workload"])
            panel_title = f"({chr(97 + j)}) {label}\\nB={f['batch_size']}, LR={f['lr']:g}"
        else:
            panel_title = panel_titles[j]
        plot_trajectory_panel(ax, d, panel_title)
    fig.suptitle(title)
    return fig


def plot_workload_trajectories(records, task_filter=None):
    figures = {}
    cases = records["CASE_DATA"]
    for task in ("classification", "language", "generation"):
        if task_filter is not None and task != task_filter:
            continue
        data = [cases[cid] for w, cid in config.BASE_CASES.items()
                if w[0] == task and cid in cases]
        title = f"REAL LOGS | {task.title()} | baseline workloads"
        if task == "generation":
            title += " | FID-50k"
        for k, part in enumerate(chunks(data)):
            name = f"real_workloads_{task}_{k:02d}"
            figures[name] = plot_trajectories(part, title, name)
    if task_filter not in (None, "generation"):
        return figures
    data = [cases[cid] for cid in config.MNIST_GENERATION_CASES.values()
            if cid in cases]
    if data:
        figures["real_workloads_generation_mnist"] = plot_trajectories(data, "REAL LOGS | MNIST | optional generation | FID-50k",
                          "real_workloads_generation_mnist")
    print("Completed smoke tests:", sum(cid in cases for cid in config.PILOT_CASES),
          "/", len(config.PILOT_CASES))
    return figures


def matched_design(records, d):
    if any((cid not in records['CASE_DATA'] for _, cid in d['items'])):
        return None
    ds = [records['CASE_DATA'][cid] for _, cid in d['items']]
    if any((x['seeds'] != ds[0]['seeds'] or not np.array_equal(x['betas'], ds[0]['betas']) for x in ds)):
        return None
    if d.get('terminal') == 'own':
        epochs = [x['case']['flags']['total_epoch'] for x in ds]
    else:
        ends = {x['case']['flags']['total_epoch'] for x in ds}
        if len(ends) != 1:
            return None
        epochs = [next(iter(ends))] * len(ds)
    if any((t not in x['epochs'] for x, t in zip(ds, epochs))):
        return None
    vals = [x['values'][:, np.flatnonzero(x['epochs'] == t)[0], :] for x, t in zip(ds, epochs)]
    return (ds, epochs, vals)


def risk_contrast(task, v):
    r = 100 - v if task == 'classification' else v
    den = r[:, 1:] + r[:, [0]]
    return np.divide(r[:, 1:] - r[:, [0]], den, out=np.zeros_like(den), where=den > 0)


def nominal_epoch_steps(case):
    f = case['flags']
    if f['task'] == 'language' or f['parallel'] or f['grad_accumulation'] != 1:
        return None
    N = case['subset'] or config.IMAGE_INFO[f['dataset']][3]
    return math.ceil(N / f['batch_size'])


def plot_response_panel(ax, d, matched):
    ds, epochs, vals = matched
    task = d['workload'][0]
    kind = d['kind']
    h = 1 / (1 - ds[0]['betas'])
    normalize = kind == 'batch' and all((nominal_epoch_steps(x['case']) is not None for x in ds))
    relative = kind == 'dataset'
    for j, ((label, _), x, v) in enumerate(zip(d['items'], ds, vals)):
        gain = -risk_contrast(task, v) if relative else METRIC_SPEC[task][3] * (v[:, 1:] - v[:, [0]])
        xx = h / nominal_epoch_steps(x['case']) if normalize else h
        mean_curve(ax, xx, gain, color=COLORS[j % len(COLORS)], label=label)
    ax.axhline(0, color=THEORY, ls='--', lw=0.9, label='Online baseline')
    if normalize:
        ax.axvline(1, color='.55', ls=':', lw=0.9, label='One nominal epoch')
    ax.set(xscale='log', xlabel='EMA memory / nominal epoch' if normalize else 'EMA memory (updates)', ylabel='Relative improvement contrast' if relative else METRIC_SPEC[task][2], title=config.workload_label(d['workload']))
    ax.legend(ncol=2, fontsize=7.5)


def plot_response_groups(records, kind_filter=None):
    figures = {}
    buckets = defaultdict(list)
    pending = []
    for name, d in config.DESIGNS.items():
        if kind_filter is not None and d['kind'] != kind_filter:
            continue
        if d['kind'] in ('landscape', 'optimal_memory', 'minimax'):
            continue
        m = matched_design(records, d)
        if m is None:
            pending.append(name)
            continue
        if len(d['items']) < 3:
            continue
        buckets[d['kind'], d['workload'][0]].append((d, m))
    for (kind, task), items in buckets.items():
        for k, part in enumerate(chunks(items, 6)):
            fig, axs = panel_grid(len(part))
            for j, (ax, (d, m)) in enumerate(zip(axs, part)):
                plot_response_panel(ax, d, m)
                ax.set_title(f'({chr(97 + j)}) ' + ax.get_title())
            note = ' | own terminal epochs' if kind == 'horizon' else ' | matched terminal epoch'
            if kind in ('dataset', 'conditioning', 'architecture'):
                note += ' | descriptive workload comparison'
            if kind == 'optimizer':
                note += ' | fixed LR, not optimizer-tuned'
            fig.suptitle(f"REAL LOGS | {task.title()} | {kind.replace('_', ' ').title()}" + note)
            figures[f'real_{kind}_{task}_{k:02d}'] = fig
    print('Completed response blocks:', sum(map(len, buckets.values())), '| Waiting:', len(pending))
    return figures


def plot_unplanned_logs(records):
    figures = {}
    used = {r['path'] for x in records['CASE_DATA'].values() for r in x['runs']}
    planned_paths = {r['path'] for r in records['REAL_RECORDS'] if any((case_matches(p, r) for p in config.PLAN.values()))}
    groups = defaultdict(list)
    for r in records['REAL_RECORDS']:
        if r['path'] in used or r['path'] in planned_paths:
            continue
        cfg = r['cfg']
        if cfg.get('model') not in config.SELECTED_MODELS[cfg['task']] or cfg.get('dataset') not in config.SELECTED_DATASETS[cfg['task']]:
            continue
        groups[_fingerprint(cfg)].append(r)
    buckets = defaultdict(list)
    for group in groups.values():
        seeds = [r['cfg']['seed'] for r in group]
        cfg = group[0]['cfg']
        if len(seeds) < config.MIN_PAPER_SEEDS or len(set(seeds)) != len(seeds):
            continue
        if len(cfg['ema_decay']) < 2:
            continue
        ep = sorted(set.intersection(*(set(r['values']) for r in group)))
        if len(ep) < 2 or cfg.get('total_epoch') not in ep:
            continue
        if cfg['task'] == 'language' and any((cfg['total_epoch'] not in r['tests'] for r in group)):
            continue
        data = dict(case={'flags': cfg}, epochs=np.array(ep), betas=np.array(cfg['ema_decay']), values=np.array([[r['values'][t] for t in ep] for r in group]))
        buckets[cfg['task']].append(data)
    for task, items in buckets.items():
        for k, part in enumerate(chunks(items, 6)):
            fig, axs = panel_grid(len(part))
            for j, (ax, d) in enumerate(zip(axs, part)):
                f = d['case']['flags']
                plot_trajectory_panel(ax, d, f"({chr(97 + j)}) {f['model']} / {f['dataset']}\n{f.get('optim', '?')}, B={f.get('batch_size', '?')}, LR={f.get('lr', '?')}")
            fig.suptitle(f'REAL LOGS | {task.title()} | unplanned configurations (separate)')
            figures[f'real_unplanned_{task}_{k:02d}'] = fig
    return figures


def grid_optima(records):
    optima = []
    for cid, d in records['CASE_DATA'].items():
        if d['case']['tier'] == 'pilot':
            continue
        f = d['case']['flags']
        h = np.r_[1.0, 1 / (1 - d['betas'])]
        steps = nominal_epoch_steps(d['case'])
        for j, t in enumerate(d['epochs']):
            v = d['values'][:, j, :]
            score = METRIC_SPEC[f['task']][3] * v
            opt = h[np.argmax(score, axis=1)]
            pooled = float(h[np.argmax(score.mean(0))])
            optima.append(dict(case_id=cid, epoch=int(t), model=f['model'], dataset=f['dataset'], optimizer=f['optim'], pooled_memory=pooled, seed_optima=opt.tolist(), upper_grid_edge_fraction=float(np.mean(opt == h[-1])), pooled_memory_over_nominal_epoch=pooled / steps if steps is not None else None))
    return optima




def plot_generation_modes(records, dataset='cifar10'):
    if dataset == 'cifar10':
        workloads, cases = (config.GENERATION_WORKLOADS, config.BASE_CASES)
        name = 'real_generation_modes'
    elif dataset == 'mnist':
        workloads, cases = (config.MNIST_GENERATION_WORKLOADS, config.MNIST_GENERATION_CASES)
        name = 'real_generation_modes_mnist'
    else:
        raise ValueError(f'No planned generation modes for {dataset}')
    complete = []
    for model in dict.fromkeys((w[1] for w in workloads)):
        u = cases[config.workload('generation', model, dataset, False)]
        c = cases[config.workload('generation', model, dataset, True)]
        if u not in records['CASE_DATA'] or c not in records['CASE_DATA']:
            continue
        un, co = (records['CASE_DATA'][u], records['CASE_DATA'][c])
        if un['seeds'] != co['seeds'] or not np.array_equal(un['betas'], co['betas']):
            continue
        try:
            guided = [read_cfg_result(r) for r in co['runs']]
        except (ValueError, KeyError, OSError, TypeError) as exc:
            print('Invalid CFG:', model, exc)
            continue
        if any((v is None for v in guided)):
            continue
        complete.append((model, un, co, np.asarray(guided)))
    if not complete:
        print(f'{dataset}: CFG comparison awaits final generation checkpoints and CFG evaluation.')
        return
    fig, axs = panel_grid(len(complete))
    for j, (ax, (model, un, co, gu)) in enumerate(zip(axs, complete)):
        h = np.r_[1.0, 1 / (1 - co['betas'])]
        for k, (label, v) in enumerate([('Unconditional', un['values'][:, -1, :]), ('Conditional, no CFG', co['values'][:, -1, :]), (f'Conditional, CFG={config.CFG_SCALE:g}', gu)]):
            mean_curve(ax, h, v, limits=(0, np.inf), color=COLORS[k], label=label)
        ax.set(xscale='log', xlabel='EMA memory (h=1: online)', ylabel='FID-50k', title=f'({chr(97 + j)}) {model}')
        ax.legend()
    fig.suptitle(f'REAL LOGS | {dataset.upper()} | final generation modes')
    return fig


