#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"

# Uncomment one command at a time.

# Classification: CIFAR-10 / ResNet-18
python main.py --task classification --dataset cifar10 --model resnet18 --in_chans 3 --image_size 32 --num_classes 10 --loss cross_entropy --optim adamw --lr 0.001 --batch_size 64 --total_epoch 1 --num_workers 0

# Classification: CIFAR-100 / ResNet-18
# python main.py --task classification --dataset cifar100 --model resnet18 --in_chans 3 --image_size 32 --num_classes 100 --loss cross_entropy --optim adamw --lr 0.001 --batch_size 64 --total_epoch 1 --num_workers 0

# Classification: MNIST / LeNet
# python main.py --task classification --dataset mnist --model lenet --in_chans 1 --image_size 28 --num_classes 10 --loss cross_entropy --optim adamw --lr 0.001 --batch_size 64 --total_epoch 1 --num_workers 0

# Classification: CIFAR-10 / ViT-Tiny
# python main.py --task classification --dataset cifar10 --model vit_tiny --in_chans 3 --image_size 32 --num_classes 10 --patch_size 4 --loss cross_entropy --optim adamw --lr 0.001 --batch_size 32 --total_epoch 1 --num_workers 0

# Generation: CIFAR-10 / unconditional UNet
# python main.py --task generation --dataset cifar10 --model unet_32 --in_chans 3 --image_size 32 --num_classes 10 --class_cond False --loss mse --optim adamw --lr 0.0001 --batch_size 8 --total_epoch 1 --num_workers 0 --sample_freq 1 --sample_size 4 --sample_steps 5 --gen_eval_every 0

# Generation: CIFAR-10 / class-conditional UNet
# python main.py --task generation --dataset cifar10 --model unet_32 --in_chans 3 --image_size 32 --num_classes 10 --class_cond True --drop_label_prob 0.1 --loss mse --optim adamw --lr 0.0001 --batch_size 8 --total_epoch 1 --num_workers 0 --sample_freq 1 --sample_size 4 --sample_steps 5 --gen_eval_every 0

# Generation: CIFAR-10 / unconditional DiT
# python main.py --task generation --dataset cifar10 --model dit_s --in_chans 3 --image_size 32 --num_classes 10 --patch_size 4 --class_cond False --loss mse --optim adamw --lr 0.0001 --batch_size 16 --total_epoch 1 --num_workers 0 --sample_freq 1 --sample_size 4 --sample_steps 5 --gen_eval_every 0

# Generation: CIFAR-10 / class-conditional DiT
# python main.py --task generation --dataset cifar10 --model dit_s --in_chans 3 --image_size 32 --num_classes 10 --patch_size 4 --class_cond True --drop_label_prob 0.1 --loss mse --optim adamw --lr 0.0001 --batch_size 16 --total_epoch 1 --num_workers 0 --sample_freq 1 --sample_size 4 --sample_steps 5 --gen_eval_every 0

# Language modeling: PTB / LSTM
# python main.py --task language --dataset ptb --model lstm_200 --loss cross_entropy --optim adamw --lr 0.001 --batch_size 20 --bptt 35 --total_epoch 1 --num_workers 0

# Language modeling: local text / LSTM (data/text/train.txt, valid.txt, test.txt)
# python main.py --task language --dataset text --data_dir ./data/text --model lstm_200 --loss cross_entropy --optim adamw --lr 0.001 --batch_size 20 --bptt 35 --total_epoch 1 --num_workers 0
