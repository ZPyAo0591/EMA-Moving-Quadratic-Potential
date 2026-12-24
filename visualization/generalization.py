""" Generalization utilities. """

from .common import COLORS, THEORY, mean_curve
import numpy as np
import matplotlib.pyplot as plt
from experiments import config
from .data import read_gap_result

GAP_BLOCKS = ('architecture_cifar10', 'optimizer_lenet', 'batch_lenet', 'lr_lenet')


GAP_CASES = list(dict.fromkeys((cid for name in GAP_BLOCKS for _, cid in config.DESIGNS[name]['items'])))


OPTIONAL_GAP_BLOCKS = ('minimax_batch', 'minimax_lr', 'minimax_horizon')


def generalization_observations(records, blocks=GAP_BLOCKS):
    observations = {}
    for name in blocks:
        items = config.DESIGNS[name]['items']
        complete = []
        for label, cid in items:
            if cid not in records['CASE_DATA']:
                continue
            d = records['CASE_DATA'][cid]
            vals = [read_gap_result(record) for record in d['runs']]
            if any((v is None for v in vals)):
                continue
            complete.append((label, d, np.asarray(vals)))
        if len(complete) != len(items):
            print(f'Generalization {name}: {len(complete)}/{len(items)} matched cases; pending.')
            continue
        series = []
        for label, data, values in complete:
            h = np.r_[1.0, 1 / (1 - data["betas"])]
            train, test = values[:, 0, :], values[:, 1, :]
            gap = test - train
            np.testing.assert_allclose(test - test[:, :1], train - train[:, :1] + gap - gap[:, :1], atol=1e-12)
            series.append(dict(label=label, h=h, values=[gap, train - train[:, :1], gap - gap[:, :1], test - test[:, :1]]))
        observations[name] = dict(series=series, title=f"REAL CHECKPOINTS | {name} | clean full-split cross-entropy")
    return observations


def plot_generalization(observations):
    fig, axs = plt.subplots(2, 2, figsize=(11, 7.8), layout="constrained")
    for j, row in enumerate(observations["series"]):
        for ax, arr in zip(axs.flat, row["values"]):
            mean_curve(ax, row["h"], arr, color=COLORS[j % len(COLORS)], marker="o", ms=3, label=row["label"])
    for k, (ax, title, ylabel) in enumerate(zip(axs.flat, ['Signed gap', 'Empirical risk difference', 'Generalization-gap difference', 'Test risk difference'], ['Test CE − train CE', 'Δ train CE', 'Δ gap', 'Δ test CE'])):
        ax.axhline(0, color=THEORY, ls='--')
        ax.set(xscale='log', xlabel='EMA memory (1: online)', ylabel=ylabel, title=f'({chr(97 + k)}) {title}')
        ax.legend(fontsize=7.5, ncol=2)
    fig.suptitle(observations["title"])
    return fig


def generalization(records, *, include_minimax=False):
    blocks = GAP_BLOCKS + OPTIONAL_GAP_BLOCKS if include_minimax else GAP_BLOCKS
    return {"real_generalization_" + name: plot_generalization(obs)
            for name, obs in generalization_observations(records, blocks).items()}
