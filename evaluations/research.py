import subprocess
import sys

from experiments import config
from visualization.data import (
    final_checkpoint,
    cfg_result_path,
    read_cfg_result,
    gap_result_path,
    read_gap_result,
)
from visualization.generalization import GAP_BLOCKS, OPTIONAL_GAP_BLOCKS

def cli_value(v):
    if isinstance(v, bool):
        return [str(v)]
    if isinstance(v, (tuple, list)):
        return [str(x) for x in v]
    return [str(v)]

def cfg_eval_args(case, record):
    f = dict(case['flags'], train=False, eval=True)
    ckpt = final_checkpoint(record)
    argv = [sys.executable, '-m', 'evaluations.cfg_eval', '--mqp_cfg_scale', str(config.CFG_SCALE), '--mqp_cfg_output', str(cfg_result_path(record).resolve())]
    for k, v in f.items():
        argv += ['--' + k, *cli_value(v)]
    argv += ['--seed', str(record['cfg']['seed']), '--data_dir', str(config.DATA_ROOT.resolve()), '--logdir', str(record['path'].parent.resolve()), '--resume', str(ckpt.resolve())]
    return argv

def evaluate_generation(records, *, stage):
    if stage == 'generation':
        cond_cases = [config.BASE_CASES[w] for w in config.GENERATION_WORKLOADS if w[3]]
    elif stage == 'generation_mnist':
        cond_cases = [config.MNIST_GENERATION_CASES[w] for w in config.MNIST_GENERATION_WORKLOADS if w[3]]
    else:
        raise RuntimeError('Select generation or generation_mnist before enabling CFG evaluation.')
    if any((cid not in records['CASE_DATA'] for cid in cond_cases)):
        raise RuntimeError('Complete all conditional generation seeds first.')
    for cid in cond_cases:
        for r in records['CASE_DATA'][cid]['runs']:
            if read_cfg_result(r) is not None:
                continue
            if not final_checkpoint(r).is_file():
                raise FileNotFoundError(final_checkpoint(r))
            subprocess.run(cfg_eval_args(config.PLAN[cid], r), cwd=config.REPO_ROOT.resolve(), check=True)
            if read_cfg_result(r) is None:
                raise RuntimeError('CFG result missing.')

def evaluate_generalization(records, blocks=GAP_BLOCKS, *, include_minimax=False):
    if include_minimax:
        blocks = GAP_BLOCKS + OPTIONAL_GAP_BLOCKS
    cases = list(dict.fromkeys((cid for name in blocks for _, cid in config.DESIGNS[name]['items'])))
    for cid in cases:
        if cid not in records['CASE_DATA']:
            print('Generalization evaluation awaits matched seeds:', cid, config.workload_label(config.PLAN[cid]['workload']))
            continue
        for record in records['CASE_DATA'][cid]['runs']:
            if read_gap_result(record) is not None:
                continue
            ckpt = final_checkpoint(record)
            if not ckpt.is_file():
                raise FileNotFoundError(ckpt)
            f = dict(config.PLAN[cid]['flags'], train=False, eval=True, num_workers=0)
            out = gap_result_path(record)
            out.parent.mkdir(parents=True, exist_ok=True)
            argv = [sys.executable, '-m', 'evaluations.generalization_eval', '--mqp_gap_output', str(out.resolve())]
            for k, v in f.items():
                argv += ['--' + k, *cli_value(v)]
            argv += ['--seed', str(record['cfg']['seed']), '--data_dir', str(config.DATA_ROOT.resolve()), '--logdir', str(record['path'].parent.resolve()), '--resume', str(ckpt.resolve())]
            subprocess.run(argv, cwd=config.REPO_ROOT.resolve(), check=True)
            if read_gap_result(record) is None:
                raise RuntimeError('Missing evaluation output.')
