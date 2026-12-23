#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"

common="--total_epoch 1 --num_workers 0 --optim adamw --ema_decay 0.99 0.999 --eval True --parallel False --logdir ./results"
cls="--loss cross_entropy --lr 0.001 --batch_size 128"
gen="--loss mse --lr 0.0001 --batch_size 16 --num_classes 10 --sample_freq 1 --sample_size 8 --sample_steps 1 --solver euler --eval_every 1 --save_every 1 --num_samples 64"
lang="--loss cross_entropy --lr 0.001 --batch_size 64 --bptt 35"
gpt="--loss cross_entropy --lr 0.0003 --batch_size 32 --bptt 128 --block_size 1024"

cases=(
    "--task classification --dataset cifar10 --model resnet18 --in_chans 3 --image_size 32 --num_classes 10 $cls"
    "--task classification --dataset cifar100 --model resnet18 --in_chans 3 --image_size 32 --num_classes 100 $cls"
    "--task classification --dataset mnist --model lenet --in_chans 1 --image_size 28 --num_classes 10 --mqp_schedule_compare $cls"
    "--task classification --dataset cifar10 --model vit_tiny --in_chans 3 --image_size 32 --num_classes 10 --patch_size 4 $cls"
    "--task generation --dataset cifar10 --model unet_32 --class_cond False --in_chans 3 --image_size 32 $gen"
    "--task generation --dataset cifar10 --model unet_32 --class_cond True --drop_label_prob 0.1 --in_chans 3 --image_size 32 $gen"
    "--task generation --dataset cifar10 --model dit_s --patch_size 2 --class_cond False --in_chans 3 --image_size 32 $gen"
    "--task generation --dataset cifar10 --model dit_s --patch_size 2 --class_cond True --drop_label_prob 0.1 --in_chans 3 --image_size 32 $gen"
    "--task language --dataset ptb --model lstm_200 $lang"
    "--task language --dataset ptb --model gpt2_tiny $gpt"
    "--task language --dataset wikitext2 --model gpt2_tiny --tie_weights True $gpt"
    "--task language --dataset wikitext2 --model gpt2_mini --tie_weights True $gpt"
    "--task language --dataset wikitext103 --model gpt2_tiny --tie_weights True $gpt"
)

# Optional MNIST generation smoke tests (native 28x28, grayscale).
if [[ "${EMA_MNIST_SMOKE:-0}" == "1" ]]; then
    mnist_gen="$gen --in_chans 1 --image_size 28"
    cases+=(
        "--task generation --dataset mnist --model unet_28 --class_cond False $mnist_gen"
        "--task generation --dataset mnist --model unet_28 --class_cond True --drop_label_prob 0.1 $mnist_gen"
        "--task generation --dataset mnist --model dit_s --patch_size 2 --class_cond False $mnist_gen"
        "--task generation --dataset mnist --model dit_s --patch_size 2 --class_cond True --drop_label_prob 0.1 $mnist_gen"
    )
fi

failed=0
for i in "${!cases[@]}"; do
    echo "[$((i + 1))/${#cases[@]}] ${cases[$i]}"
    if python -u -m hooks.notebook $common ${cases[$i]}; then
        echo "PASS"
    else
        echo "FAIL"
        failed=$((failed + 1))
    fi
done

echo "Passed: $((${#cases[@]} - failed))/${#cases[@]}, Failed: $failed"
exit "$((failed > 0))"
