# 训练中的指标计算

`main.py` 的 `def eval(...)` 负责遍历验证集、前向或采样、选择在线或 EMA 权重及写日志。每批输出交给 `Evaluator`，遍历完成后调用 `compute()`，得到可直接写日志的浮点数字典。

## 分类

```python
from evaluations import Evaluator

evaluator = Evaluator("classification")
for logits, targets in validation_batches:
    evaluator.update_classification(logits, targets)
metrics = evaluator.compute()  # {"loss": ..., "top1": ...}
```

`logits` 是 `[N, C]` 的原始模型输出，`targets` 是 `[N]` 的整数类别索引，类型为 `torch.long`，两者在同一个设备上。交叉熵和 Top-1 按样本汇总，`top1` 取值为 0 到 1。

## 语言模型

```python
evaluator = Evaluator("language")
for mean_nll, num_tokens in validation_batches:
    evaluator.update_language(mean_nll, num_tokens=num_tokens)
metrics = evaluator.compute()  # {"loss": ..., "perplexity": ...}
```

`mean_nll` 是有效 token 上的平均负对数似然，`num_tokens` 是实际参与 loss 的目标 token 数。比如交叉熵使用 `ignore_index=-100` 时，可以传 `targets.ne(-100).sum().item()`。如果 loss 已经是整个验证集的每 token 均值，只调用一次即可。Perplexity 是全局 token 加权平均 loss 的指数。

## 生成

已有 PyTorch 和匹配的 torchvision 时，用 `python -m pip install -r evaluations/requirements.txt` 安装 FID 的依赖。首次使用会下载 Inception 权重。

```python
# 固定参考集时，放在训练循环外初始化一次。
evaluator = Evaluator("flow", device=device)
for real_images in reference_batches:
    evaluator.update_fid(real_images, real=True)

def eval_fid(sample_batches, evaluator):
    evaluator.reset()
    for images in sample_batches:
        evaluator.update_fid(images, real=False)
    return evaluator.compute()  # {"fid": ...}
```

`sample_batches` 由调用方用选定权重采样后按批提供。图像形状为 `[N, C, H, W]`，支持 `[0, 1]` 浮点图像和 `[0, 255]` 的 `uint8` 图像。灰度图会扩为三通道。真实图和生成图各至少需要两张。

在线和 EMA 权重各调用一次 `eval_fid`。每次 `reset()` 只清空生成图统计量。换真实参考集时创建新实例。分类和语言模型切换权重或开始下一轮验证时，也可以调用 `reset()`。指标以当前进程收到的数据为准，多卡时由调用方决定如何汇集评估数据。

旧的 `evaluate_split`、`generation_evaluator` 和 checkpoint 评估入口改由训练脚本里的调用替代。若实验仍用 `PredictionHistory` 跟踪 logits，可将旧模块保留在实验代码中。
