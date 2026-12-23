"""Figures utilities."""
from . import common
from .common import (
    CHECKS,
    MAIN_SOURCE_FIGURES,
    plt,
)

import copy
import re
from matplotlib.gridspec import GridSpec


MAIN_RENDERED=set()
MAIN_FIGURE_PLAN = [
    ("M1","01_geometry_schedules",[0,1],2,"Schedule-dependent tracking"),
    ("M2","02_spectral_sharpness",[0,1],2,"Finite-time spectral sharpness"),
    ("M3","04_risk_decomposition",[0,1,2,3],2,"Predictive risk decomposition"),
    ("M4","09_expected_correlated",[0,1],2,"Expected risk and correlated history"),
    ("M5","05b_generalization_mechanisms",[0,1,2,3],2,"Sample influence, generalization and population risk"),
    ("M6","06_dataset_exposure",[0,1],2,"Dataset variance and retained exposure"),
    ("M7","07_gap_transfer",[0,1,2,3],2,"Generalization-gap transfer"),
]
def main_subset(source_name, indices, ncols, title, export_name):
    if source_name not in MAIN_SOURCE_FIGURES:
        print(f"Missing {source_name}; run the corresponding appendix cell first.")
        return
    # Deep-copy the original figure: original appendix artists remain untouched.
    fig=copy.deepcopy(MAIN_SOURCE_FIGURES[source_name])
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
    MAIN_RENDERED.add(export_name)
    plt.close(fig)


def render_main(label):
    if label=="M2-real":
        main_subset("real_scalar_cross_architecture",[0,1,2,3],2,
                    "M2 | Real B.1 / B.2 / C.1 diagnostics (beta=0.99)","main_m2_real")
        return
    if label=="M9":
        name="10_optimization_landscape"
        if name not in MAIN_SOURCE_FIGURES:
            print("Run the appendix landscape first."); return
        fig=copy.deepcopy(MAIN_SOURCE_FIGURES[name])
        from IPython.display import display
        if common.EXPORT_FIGURES:
            fig.savefig(common.FIG_DIR/"main_m9.pdf",bbox_inches="tight")
            fig.savefig(common.FIG_DIR/"main_m9.png",dpi=300,bbox_inches="tight")
        display(fig); MAIN_RENDERED.add("main_m9"); plt.close(fig); return
    if label=="M8":
        if "08_cpu_control_metrics" in MAIN_SOURCE_FIGURES:
            main_subset("08_cpu_control_metrics",[0],1,
                        "M8 layout preview | CPU SGD control, NOT repository results","main_m8_preview")
        else:
            print("Run the CPU preview first.")
        return
    for key,source,panels,ncols,title in MAIN_FIGURE_PLAN:
        if key==label:
            main_subset(source,panels,ncols,f"{key} | {title} (theory control)",f"main_{key.lower()}")
            return
    raise ValueError(f"Unknown main figure: {label}")
def main_figure(number):
    render_main(f"M{number}")
def audit():
    print("Theory and CPU-preview figures:",len(MAIN_SOURCE_FIGURES))
    for key,value in CHECKS.items(): print(key,":",value)
    assert {"05b_generalization_mechanisms","05c_generalization_sweeps","05d_bound_sweeps"} <= set(MAIN_SOURCE_FIGURES)
    assert {f"main_m{i}" for i in range(1,10) if i!=8} | {"main_m8_preview"} <= MAIN_RENDERED
    print("All nine main demo figures rendered; no real training was launched.")
