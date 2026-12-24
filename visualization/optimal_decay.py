""" Optimal Decay utilities. """

from .common import COLORS, THEORY, mean_curve
import numpy as np
import matplotlib.pyplot as plt
from .performance import nominal_epoch_steps
from experiments import config

def minimax_observations(records):
    """Empirical grid optima, not a theoretical minimax or held-out estimate."""
    name = 'real_minimax_resnet18'
    rows = {}
    for key, cid in config.MINIMAX_CASES.items():
        d = records['CASE_DATA'].get(cid)
        if d is None:
            continue
        f = d['case']['flags']
        idx = np.flatnonzero(d['epochs'] == f['total_epoch'])
        if len(idx) != 1:
            continue
        scores = d['values'][:, idx[0], :]
        h = np.r_[1.0, 1 / (1 - d['betas'])]
        gain = scores - scores[:, :1]
        mu = gain.mean(0)
        best = int(np.argmax(mu))
        rows[key] = dict(h=h, gain=gain, scores=scores, best=best, steps=nominal_epoch_steps(d['case']) * f['total_epoch'])
    batch_keys = [(B, 1.0, 1.0) for B in config.BATCH_GRID]
    lr_keys = [(config.MINIMAX_BASE_BATCH, r, 1.0) for r in config.MINIMAX_LR_RATIOS]
    horizon_keys = [(config.MINIMAX_BASE_BATCH, 1.0, r) for r in config.MINIMAX_HORIZONS]
    required = set(batch_keys + lr_keys + horizon_keys)
    print(f'Empirical minimax grid: {len(rows)}/{len(config.MINIMAX_CASES)} configurations; one-factor slices: {len(required & rows.keys())}/{len(required)}')
    fit_keys = [k for k, r in rows.items() if 1 < r['best'] < len(r['h']) - 1]

    def features(k):
        B, lr_ratio, _ = k
        return [1.0, np.log(B / config.MINIMAX_BASE_BATCH), np.log(lr_ratio), np.log(rows[k]['steps'])]
    fit = None
    if len(fit_keys) >= 5:
        X = np.array([features(k) for k in fit_keys])
        y = np.log([rows[k]['h'][rows[k]['best']] for k in fit_keys])
        if np.linalg.matrix_rank(X) == 4:
            coef = np.linalg.lstsq(X, y, rcond=None)[0]
            fit = dict(intercept=float(coef[0]), batch=float(coef[1]), lr=float(coef[2]), nominal_steps=float(coef[3]), n=len(fit_keys), log_rmse=float(np.sqrt(np.mean((X @ coef - y) ** 2))))
    grid_results = []
    for (B, lr_ratio, horizon), r in rows.items():
        h, gain, best = (r['h'], r['gain'], r['best'])
        grid_results.append(dict(batch=B, lr=config.MINIMAX_BASE_LR * lr_ratio, epochs=int(config.MINIMAX_BASE_EPOCHS * horizon), nominal_steps=r['steps'], beta_star=float(1 - 1 / h[best]), h_star=float(h[best]), mean_gain=float(gain.mean(0)[best]), improved_betas=(1 - 1 / h[gain.mean(0) > 0]).tolist(), betas=(1 - 1 / h).tolist(), seed_top1=r['scores'].tolist()))
    report = dict(protocol='descriptive_test_top1_grid_v1', records=grid_results, fit=fit)
    if not required <= rows.keys():
        print('Six-panel figure awaits all three one-factor slices; no missing curves are imputed.')
        return None, report
    predicted_memory = {k: float(np.exp(np.dot(features(k), coef))) for k in rows} if fit is not None else {}
    return dict(rows=rows, batch_keys=batch_keys, lr_keys=lr_keys,
                horizon_keys=horizon_keys, fit_keys=fit_keys, fit=fit,
                predicted_memory=predicted_memory,
                base_batch=config.MINIMAX_BASE_BATCH,
                title="REAL LOGS | ResNet18 / CIFAR-10 | descriptive test-set grid analysis"), report


def plot_minimax(observations):
    if observations is None:
        return None
    rows = observations["rows"]
    batch_keys = observations["batch_keys"]
    lr_keys = observations["lr_keys"]
    horizon_keys = observations["horizon_keys"]
    fit_keys = observations["fit_keys"]
    fit = observations["fit"]
    predicted_memory = observations["predicted_memory"]
    fig, axs = plt.subplots(2, 3, figsize=(15, 8), layout='constrained')
    a, b, c, d, e, f = axs.flat
    for j, key in enumerate(batch_keys):
        r = rows[key]
        mean_curve(a, r['h'], r['gain'], color=COLORS[j % len(COLORS)], label=f'B={key[0]}')
        a.scatter(r['h'][r['best']], r['gain'].mean(0)[r['best']], color=COLORS[j % len(COLORS)], marker='x', zorder=5)
    for j, key in enumerate(lr_keys):
        r = rows[key]
        mean_curve(b, r['h'], r['gain'], color=COLORS[j % len(COLORS)], label=f'LR×{key[1]:g}')
    for j, key in enumerate(horizon_keys):
        if key == (observations["base_batch"], 1.0, 1.0):
            continue
        r = rows[key]
        mean_curve(b, r['h'], r['gain'], color=COLORS[j % len(COLORS)], ls='--', label=f'Epochs×{key[2]:g}')
    for ax, title in [(a, '(a) Batch sweep'), (b, '(b) LR and horizon sweeps')]:
        ax.axhline(0, color=THEORY, ls=':')
        ax.set(xscale='log', xlabel='EMA memory (updates)', ylabel='Top-1 gain (pp)', title=title)
        ax.legend(fontsize=7, ncol=2)
    if fit is not None:
        for j, key in enumerate(batch_keys):
            r = rows[key]
            predicted = predicted_memory[key]
            mean_curve(c, r['h'] / predicted, r['gain'], color=COLORS[j % len(COLORS)], label=f'B={key[0]}')
        c.axvline(1, color=THEORY, ls=':')
        c.set(xscale='log', xlabel='Memory / fitted memory', ylabel='Top-1 gain (pp)', title='(c) In-sample rescaling')
        c.legend(fontsize=7, ncol=2)
        predicted = np.array([predicted_memory[k] for k in fit_keys])
        observed = np.array([rows[k]['h'][rows[k]['best']] for k in fit_keys])
        d.loglog(predicted, observed, 'o', ms=4, alpha=0.65)
        bounds = [min(predicted.min(), observed.min()), max(predicted.max(), observed.max())]
        d.plot(bounds, bounds, '--', color=THEORY)
        d.set(xlabel='Fitted memory', ylabel='Observed grid optimum', title=f'(d) In-sample fit: B {fit["batch"]:.2f}, LR {fit["lr"]:.2f}, T {fit["nominal_steps"]:.2f}')
    else:
        for ax, title in [(c, '(c) Rescaling'), (d, '(d) Scaling fit')]:
            ax.set_title(title)
            ax.text(0.5, 0.5, 'Insufficient independent\ninterior grid optima', transform=ax.transAxes, ha='center', va='center')
            ax.set_xticks([])
            ax.set_yticks([])
    for key in batch_keys:
        r = rows[key]
        good = r['gain'].mean(0) > 0
        e.scatter(np.full(good.sum(), key[0]), r['h'][good], color=COLORS[0], s=22)
        e.scatter(key[0], r['h'][r['best']], color=COLORS[1], marker='x', s=40)
    e.scatter([], [], color=COLORS[0], label='Positive mean gain')
    e.scatter([], [], color=COLORS[1], marker='x', label='Grid optimum')
    e.set(xscale='log', yscale='log', xlabel='Batch size', ylabel='EMA memory', title='(e) Measured improvement points')
    e.legend(fontsize=7)
    for j, (label, beta) in enumerate([('Online', 0.0), ('Fixed beta=.99', 0.99), ('Fixed beta=.995', 0.995), ('Grid-best (in-sample)', None)]):
        vals = []
        for key in batch_keys:
            r = rows[key]
            idx = r['best'] if beta is None else int(np.argmin(abs(1 - 1 / r['h'] - beta)))
            vals.append(r['scores'][:, idx])
        mean_curve(f, [key[0] for key in batch_keys], np.asarray(vals).T, color=COLORS[j], label=label)
    f.set(xscale='log', xlabel='Batch size', ylabel='Test Top-1 (%)', title='(f) Descriptive pointwise envelope')
    f.legend(fontsize=7)
    fig.suptitle(observations["title"])
    return fig


def minimax(records):
    observations, report = minimax_observations(records)
    return plot_minimax(observations), report
