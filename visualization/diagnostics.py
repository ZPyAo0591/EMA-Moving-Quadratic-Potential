""" Diagnostics utilities. """

from . import common
import json
import numpy as np
import zipfile
from .data import npz_data, npz_path, final_checkpoint, read_cfg_result
from experiments import config
from .generalization import GAP_BLOCKS
from .performance import matched_design

def coverage(records):
    paper_cases = [p for p in config.PLAN.values() if p['stage'] in ('baseline', 'sweeps', 'generation')]
    done_cases = [p for p in paper_cases if p['id'] in records['CASE_DATA']]
    for key in ['task', 'dataset', 'model', 'optim', 'scheduler']:
        planned = {p['flags'][key] for p in paper_cases}
        done = {p['flags'][key] for p in done_cases}
        print(f'{key:10s}: completed {len(done)}/{len(planned)} distinct values')
    print('Research cases:', len(done_cases), '/', len(paper_cases))
    optional = [p for p in config.PLAN.values() if p['stage'] == 'minimax']
    print('Optional minimax cases:', sum((p['id'] in records['CASE_DATA'] for p in optional)), '/', len(optional))
    print('Optional MNIST generation cases:', sum((cid in records['CASE_DATA'] for cid in config.MNIST_GENERATION_CASES.values())), '/', len(config.MNIST_GENERATION_CASES))
    for stage in ('baseline', 'sweeps', 'generation'):
        cases = [p for p in paper_cases if p['stage'] == stage]
        print(f"{stage:12s}: {sum((p['id'] in records['CASE_DATA'] for p in cases))}/{len(cases)} complete configurations")
    print('Excluded from training: larger model presets and WikiText-103.')
    print('Core workloads completed:', sum((config.BASE_CASES[w] in records['CASE_DATA'] for w in config.CORE_WORKLOADS)), '/', len(config.CORE_WORKLOADS))
    for kind in sorted({d['kind'] for d in config.DESIGNS.values()}):
        ds = [d for d in config.DESIGNS.values() if d['kind'] == kind]
        print(f'{kind:16s}: {sum((matched_design(records, d) is not None for d in ds))}/{len(ds)} complete blocks')


REAL_EXPECTED = {'real_workloads_classification_00': 7, 'real_workloads_language_00': 3, 'real_workloads_generation_00': 4, 'real_optimizer_classification_00': 1, 'real_batch_classification_00': 1, 'real_lr_classification_00': 1, 'real_architecture_classification_00': 1, 'real_generation_modes': 2, 'real_scalar_optimizer_lenet': 4, 'real_scalar_optimizer_lenet_exact': 4, 'real_scalar_cross_architecture': 4, 'real_ema_schedule_lenet': 1, **{'real_generalization_' + name: 4 for name in GAP_BLOCKS}}


def figure_coverage(records, figures):
    missing = []
    counts = {}
    for group, expected in [('pipeline', REAL_EXPECTED)]:
        good = 0
        for name, n in expected.items():
            fig = figures.get(name)
            m = 0 if fig is None else len(fig.axes)
            if m != n:
                missing.append(f'{name}: {m}/{n} axes')
            else:
                good += 1
        counts[group] = f'{good}/{len(expected)}'
    observed = traced = cfg_count = ramp_count = 0
    for case in config.PLAN.values():
        if case["stage"] not in ("baseline", "sweeps", "generation"):
            continue
        cid = case['id']
        if cid not in records['CASE_DATA']:
            missing.append(f"{cid} {config.workload_label(case['workload'])}: {records['CASE_STATUS'][cid]}")
            continue
        for record in records['CASE_DATA'][cid]['runs']:
            observed += 1
            if not final_checkpoint(record).is_file():
                missing.append(f"{record['path']}: missing final checkpoint")
            if case['trace']:
                key = str(npz_path(record))
                if not records.get("trace_reports", {}).get(key, {}).get('exact_spectral_checks'):
                    missing.append(f"{key}: {records.get('trace_errors', {}).get(key, 'no exact checks; check the entire block')}")
                else:
                    traced += 1
            if cid == config.BASE_CASES[config.ANCHOR]:
                try:
                    _, s, _ = npz_data(record)
                    if not s or not np.array_equal(s['schedule_epoch'], records['CASE_DATA'][cid]['epochs']):
                        raise ValueError('Missing or unaligned schedule scores')
                    ramp_count += 1
                except (KeyError, ValueError, OSError, TypeError, EOFError, zipfile.BadZipFile) as exc:
                    missing.append(f"{record['path']}: {exc}")
            if case['flags']['task'] == 'generation' and case['flags']['class_cond']:
                try:
                    if read_cfg_result(record) is None:
                        raise ValueError('Missing CFG file or checkpoint')
                    cfg_count += 1
                except (KeyError, ValueError, OSError, TypeError) as exc:
                    missing.append(f"{record['path']}: {exc}")
    cases = [c for c in config.PLAN.values() if c["stage"] in ("baseline", "sweeps", "generation")]
    expected_counts = {
        "runs": sum(len(config.case_seeds(c)) for c in cases),
        "traces": sum(len(config.case_seeds(c)) for c in cases if c["trace"]),
        "schedules": len(config.case_seeds(config.PLAN[config.BASE_CASES[config.ANCHOR]])),
        "CFG": sum(len(config.case_seeds(c)) for c in cases
                   if c["flags"]["task"] == "generation" and c["flags"]["class_cond"]),
    }
    for k, found in (("runs", observed), ("traces", traced), ("schedules", ramp_count), ("CFG", cfg_count)):
        expected = expected_counts[k]
        counts[k] = f'{found}/{expected}'
        if found != expected:
            missing.append(f'{k}: {found}/{expected}')
    violations = {k: v for k, v in records.get("trace_reports", {}).items() if any((v.get(m, 0) for m in ('tracking_violations', 'spectral_violations', 'exact_spectral_violations')))}
    return dict(complete=not missing and not violations, counts=counts, missing=missing, numerical_flags=violations)


def require_all_figures(records, figures):
    report = figure_coverage(records, figures)
    if not report['complete']:
        raise RuntimeError('\n'.join(report['missing']))
    if report['numerical_flags']:
        raise RuntimeError('Review numerical trace flags')
    return report['counts']


def audit(records, figures):
    print('Appendix figure groups:', len(figures))
    if common.EXPORT_FIGURES:
        common.FIG_DIR.mkdir(exist_ok=True, parents=True)
        seen_figures = set()
        for name, fig in figures.items():
            if id(fig) in seen_figures:
                continue
            seen_figures.add(id(fig))
            rows = []
            for ai, ax in enumerate(fig.axes):
                for rec in getattr(ax, "seed_results", []):
                    rows.append(dict(panel=ai, title=ax.get_title(), label=rec['label'], x=rec['x'].tolist(), values=rec['values'].tolist(), mean=rec['mean'].tolist(), sd=rec['sd'].tolist()))
            if rows:
                (common.FIG_DIR / f'{name}_seed_statistics.json').write_text(json.dumps(rows), encoding='utf-8')
    report = figure_coverage(records, figures)
    print('Complete figure inputs:', report['complete'], report['counts'])
    print('Numerical flags:', len(report['numerical_flags']))
    for issue in report['missing'][:12]:
        print('PENDING:', issue)
    if len(report['missing']) > 12:
        print("See report['missing'] for the full list.")

    return report
