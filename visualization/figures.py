"""Compose figures from existing plotted data."""

from . import common
from .common import plt
import copy
import re
import math
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from experiments import config

def main_subset(source, indices, ncols, title, export_name):
    if source is None:
        print("Run the corresponding appendix cell first.")
        return
    fig = copy.deepcopy(source)
    axes=list(fig.axes)
    selected=[axes[i] for i in indices]
    fig.set_layout_engine(None)
    for a in axes:
        if a not in selected:
            a.remove()
    nrows=(len(selected)+ncols-1)//ncols
    fig.set_size_inches(7.1 if ncols==1 else 4.6*ncols,4.2*nrows+.2,forward=True)
    gs=GridSpec(nrows,ncols,figure=fig)
    for j,a in enumerate(selected):
        a.set_subplotspec(gs[j//ncols,j%ncols])
        a.set_title(f"({chr(97+j)}) "+re.sub(r"^\([a-z]\)\s*","",a.get_title()))
    fig.suptitle(title,fontsize=12)
    fig.set_layout_engine("constrained")
    # Reattach a manager to the copied figure for inline display, without
    # altering any original figure or its data.
    from IPython.display import display
    if common.EXPORT_FIGURES:
        common.FIG_DIR.mkdir(parents=True,exist_ok=True)
        fig.savefig(common.FIG_DIR/f"{export_name}.pdf",bbox_inches="tight")
        fig.savefig(common.FIG_DIR/f"{export_name}.png",dpi=300,bbox_inches="tight")
    display(fig)
    plt.close(fig)


def panel_grid(n, wide=False):
    cols = 1 if n == 1 else 2 if n in (2, 4) else 3 if n <= 9 else 4
    rows = math.ceil(n / cols)
    fig, axs = plt.subplots(rows, cols, figsize=(7.1 if cols == 1 else 4.6 * cols, 4.0 * rows + 0.3), squeeze=False, layout='constrained')
    for ax in axs.flat[n:]:
        ax.remove()
    return (fig, list(axs.flat[:n]))


def chunks(items, n=12):
    for i in range(0, len(items), n):
        yield items[i:i + n]


def metric_domain(task):
    return (0, 100) if task == 'classification' else (0, np.inf)


def configure_figures(*, export=False):
    common.configure_figures(export=export, directory=config.RUN_LOG_ROOT / 'figures')


def sweep_group(title, panels, *, subtitle="Measured observations"):
    """Render a group of prepared sweep panels, without generating observations."""
    from .common import plot_sweep_panel
    if not panels:
        print("No measured panels available:", title)
        return
    cols=2 if len(panels)==4 else min(3,len(panels))
    rows=(len(panels)+cols-1)//cols
    fig,axs=plt.subplots(rows,cols,figsize=(6.8 if cols==1 else 4.6*cols,3.9*rows+.25),squeeze=False,layout="constrained")
    for ax in axs.flat[len(panels):]:
        ax.remove()
    for k,(ax,panel) in enumerate(zip(axs.flat,panels)):
        if "override" in panel:
            panel["override"](ax)
            ax.set_title(f"({chr(97+k)}) "+ax.get_title())
        else:
            plot_sweep_panel(ax,**panel)
    fig.suptitle(title+" | "+subtitle)
    return fig
