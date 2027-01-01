"""Unified ICML publication styling (Times text + Computer Modern math)."""
import shutil
import numpy as np
from cycler import cycler


# Curated academic color hierarchy
COLORS = {
    "navy": "#1B4F72",     # Primary: Ours / Exact / Main subject
    "amber": "#D96B27",    # Secondary highlight: Upper bound / AdamW / Calibration
    "teal": "#1F8A70",     # Secondary smooth / Improvement zone / NS-Muon
    "purple": "#7D5BA6",   # Schedule / Multistep / Momentum
    "gold": "#C69214",     # Reference-scaled / Oscillating
    "crimson": "#C0392B",  # Counterexample (SignSGD / ReLU) / Alert
    "slate": "#7F8C8D",    # Muted baseline (Online / Constant)
    "ink": "#2C3E50",      # Reference lines / Spines / Bounds
}


def palette():
    return [
        COLORS["navy"],
        COLORS["amber"],
        COLORS["teal"],
        COLORS["purple"],
        COLORS["gold"],
        COLORS["crimson"],
        COLORS["slate"],
        COLORS["ink"],
    ]


def paper_style(
    font_size=9.2,
    line_width=1.8,
    marker_size=4.2,
    grid=True,
    colors=None,
    usetex=False,
    **kwargs,
):
    """Return rcParams matching standard ICML (Times text + Computer Modern math).

    Set ``usetex='auto'`` or ``usetex=True`` when compiling final PDFs on a
    machine with a full LaTeX + dvipng toolchain; default ``usetex=False`` uses
    Nimbus Roman / Times + Matplotlib Computer Modern (``cm``) with zero
    external binary dependencies.
    """
    use_tex = (shutil.which("latex") is not None and shutil.which("dvipng") is not None) if usetex == "auto" else bool(usetex)
    style = {
        "font.family": "serif",
        "font.serif": ["Nimbus Roman", "Times New Roman", "STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "cm",
        "font.size": font_size,
        "axes.labelsize": font_size,
        "axes.titlesize": font_size + 0.8,
        "axes.titleweight": "bold",
        "axes.linewidth": 0.75,
        "axes.edgecolor": COLORS["ink"],
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": grid,
        "axes.axisbelow": True,
        "grid.color": "#D5DEE6",
        "grid.linestyle": "--",
        "grid.alpha": 0.55,
        "grid.linewidth": 0.5,
        "xtick.labelsize": font_size - 1.0,
        "ytick.labelsize": font_size - 1.0,
        "xtick.color": "#34495E",
        "ytick.color": "#34495E",
        "xtick.direction": "out",
        "ytick.direction": "out",
        "xtick.major.size": 3.0,
        "ytick.major.size": 3.0,
        "legend.frameon": True,
        "legend.facecolor": "white",
        "legend.framealpha": 0.92,
        "legend.edgecolor": "#DCE3EA",
        "legend.fontsize": font_size - 1.8,
        "lines.linewidth": line_width,
        "lines.markersize": marker_size,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "figure.dpi": 140,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "axes.prop_cycle": cycler(color=colors if colors is not None else palette()),
    }
    if use_tex:
        style.update({
            "text.usetex": True,
            "text.latex.preamble": r"\usepackage{times}\usepackage{amsmath,amssymb,bm}",
        })
    style.update(kwargs)
    return style


def draw_slope_triangle(ax, x0, y0, x1, slope, label, color="#34495E", above=False, fontsize=7.4):
    """Draw a clean log-log reference slope triangle."""
    y1 = y0 * (x1 / x0) ** slope
    if above:
        ax.plot([x0, x0, x1], [y0, y1, y1], color=color, lw=0.9, zorder=6)
        ax.text(np.sqrt(x0 * x1), y1 * 1.15, label, fontsize=fontsize, color=color, ha="center", va="bottom")
    else:
        ax.plot([x0, x1, x1], [y0, y0, y1], color=color, lw=0.9, zorder=6)
        ax.text(x1 * 1.12, np.sqrt(y0 * y1), label, fontsize=fontsize, color=color, ha="left", va="center")


def method_label(name):
    if name == "online":
        return "Online"
    if name == "risk_minimax":
        return "Risk-Minimax"
    if name == "regret_minimax":
        return "Regret-Minimax"
    if name.startswith("ema_"):
        return rf"$\beta={name[4:]}$"
    return name.replace("_", " ").capitalize()
