#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ $# -eq 0 || "$1" == -* ]]; then
  exec python main.py "$@"
fi

NPROC="${NPROC:-1}"
if [[ ! "${NPROC}" =~ ^[1-9][0-9]*$ ]]; then
  echo "Invalid NPROC=${NPROC}; expected a positive integer." >&2
  exit 1
fi

if (( NPROC > 1 )); then
  LAUNCHER=(torchrun --nproc_per_node="${NPROC}" main.py --parallel true)
else
  LAUNCHER=(python main.py)
fi

run_cfg() {
  local cfg="$1"
  shift
  "${LAUNCHER[@]}" --config "${cfg}" "$@"
}

run_filtered_cases() {
  local cfg="$1"
  local pattern="$2"
  shift 2
  local listing line name existing seen
  local -a cases=()
  listing="$(python main.py --config "${cfg}" --list_cases)"
  while IFS= read -r line; do
    line="${line%$'\r'}"
    [[ -z "${line}" || "${line}" == Total:* ]] && continue
    name="${line%% *}"
    if [[ "${name}" =~ ${pattern} ]]; then
      seen=0
      for existing in "${cases[@]+"${cases[@]}"}"; do
        if [[ "${existing}" == "${name}" ]]; then
          seen=1
          break
        fi
      done
      if (( ! seen )); then
        cases+=("${name}")
      fi
    fi
  done <<< "${listing}"
  if [[ ${#cases[@]} -eq 0 ]]; then
    echo "No matching cases for pattern '${pattern}' in ${cfg}" >&2
    exit 1
  fi
  for name in "${cases[@]}"; do
    run_cfg "${cfg}" --case "${name}" "$@"
  done
}

target="$1"
shift

case "${target}" in
  cifar)
    run_cfg configs/benchmark_eval/cifar_resnet34.yaml "$@"
    run_cfg configs/benchmark_eval/cifar_convnext.yaml "$@"
    run_cfg configs/benchmark_eval/cifar_vit.yaml "$@"
    ;;
  imagenet)
    run_cfg configs/benchmark_eval/imagenet_resnet50.yaml "$@"
    run_cfg configs/benchmark_eval/imagenet_vit.yaml "$@"
    ;;
  generation)
    run_cfg configs/benchmark_eval/cifar_unet.yaml "$@"
    run_cfg configs/benchmark_eval/imagenet_dit.yaml "$@"
    ;;
  nlp)
    run_cfg configs/benchmark_eval/language.yaml "$@"
    ;;
  gen_cifar)
    run_cfg configs/benchmark_eval/cifar_unet.yaml "$@"
    ;;
  gen_imagenet)
    run_cfg configs/benchmark_eval/imagenet_dit.yaml "$@"
    ;;
  nlp_wiki)
    run_filtered_cases configs/benchmark_eval/language.yaml '^(lstm_|gpt30m_)' "$@"
    ;;
  nlp_large)
    run_filtered_cases configs/benchmark_eval/language.yaml '^(gpt124m_|llama124m_|llama350m_)' "$@"
    ;;
  theory)
    for cfg in configs/theory_verification/*.yaml configs/scaling_laws/*.yaml; do
      [[ -f "${cfg}" ]] || continue
      run_cfg "${cfg}" "$@"
    done
    ;;
  *)
    cfg="configs/benchmark_eval/${target%.yaml}.yaml"
    if [[ -f "${cfg}" ]]; then
      run_cfg "${cfg}" "$@"
    else
      echo "Unknown target: ${target}" >&2
      echo "Valid targets: cifar, imagenet, generation, nlp, gen_cifar, gen_imagenet, nlp_wiki, nlp_large, theory, or a config name in configs/benchmark_eval/" >&2
      exit 1
    fi
    ;;
esac
