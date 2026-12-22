#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"

common="--total_epoch 1 --num_workers 0 --optim adamw --ema_decay 0.99 0.999 --eval True --logdir ./logs/test"
cls="--loss cross_entropy --lr 0.001 --batch_size 128"
gen="--loss mse --lr 0.0001 --batch_size 16 --val_size 49999 --in_chans 3 --image_size 32 --num_classes 10 --sample_freq 1 --sample_size 8 --sample_steps 1 --solver euler --gen_eval_every 1 --num_samples 64"
lang="--loss cross_entropy --lr 0.001 --batch_size 64 --bptt 35"

cases=(
    "--task classification --dataset cifar10 --model resnet18 --in_chans 3 --image_size 32 --num_classes 10 --val_size 49998 $cls"
    "--task classification --dataset cifar100 --model resnet18 --in_chans 3 --image_size 32 --num_classes 100 --val_size 49998 $cls"
    "--task classification --dataset mnist --model lenet --in_chans 1 --image_size 28 --num_classes 10 --val_size 59998 $cls"
    "--task classification --dataset cifar10 --model vit_tiny --in_chans 3 --image_size 32 --num_classes 10 --patch_size 4 --val_size 49998 $cls"
    "--task generation --dataset cifar10 --model unet_32 --class_cond False $gen"
    "--task generation --dataset cifar10 --model unet_32 --class_cond True --drop_label_prob 0.1 $gen"
    "--task generation --dataset cifar10 --model dit_s --patch_size 4 --class_cond False $gen"
    "--task generation --dataset cifar10 --model dit_s --patch_size 4 --class_cond True --drop_label_prob 0.1 $gen"
    "--task language --dataset ptb --model lstm_200 $lang"
    "--task language --dataset text --data_dir ./data/text --model lstm_200 $lang"
)

failed=0
for i in "${!cases[@]}"; do
    echo "[$((i + 1))/${#cases[@]}] ${cases[$i]}"
    if python -u main.py $common ${cases[$i]}; then
        echo "PASS"
    else
        echo "FAIL"
        failed=$((failed + 1))
    fi
done

echo "Passed: $((${#cases[@]} - failed))/${#cases[@]}, Failed: $failed"
exit "$((failed > 0))"
