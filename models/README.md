# Models

This directory keeps the original CIFAR CNN implementations independent
of the standard ImageNet architectures. Every backbone source file
includes its paper and repository references at the top.

## Vision and generation

| Model | Implementation |
| --- | --- |
| CIFAR ResNet, VGG, DenseNet | Existing local SGDF-based code; AdaBelief upstream experiment reference |
| ImageNet ResNet, VGG, DenseNet | Direct TorchVision constructors, no duplicated source files |
| ConvNeXt-T | TorchVision, with a 2x2 stride-2 CIFAR stem |
| ViT | timm VisionTransformer |
| MLP, LeNet | Local diagnostic models |
| U-Net | Existing local Flow Matching implementation, based on g4vrel/CFM |
| DiT | Existing DiT implementation, unchanged except for citation comments |

All models are initialized from scratch. The CIFAR ResNet, VGG,
DenseNet, ConvNeXt, ViT, LeNet, U-Net, DiT and GPT-2 executable
code is unchanged from the preceding standard models package.

Direct local constructors always retain their CIFAR architectures:

```python
from models.classification.resnet import ResNet50
from torchvision.models import resnet50

cifar_model = ResNet50(num_classes=100)
imagenet_model = resnet50(weights=None, num_classes=1000)
```

The same distinction applies to VGG and DenseNet. No separate
ImageNet Python backbone file is introduced. The existing
`build_model(args, channels, num_classes, image_size)` interface
supports `stem="cifar"` or `stem="imagenet"`; an explicit stem takes
priority, and the ImageNet dataset name is the default fallback.
The image size alone no longer switches the CNN implementation.
The legacy `MODEL_CONSTRUCTORS` mapping retains local CIFAR CNNs.

When updating `main.py`, either import the native TorchVision models
directly in its `build_model` function or call `models.factory.build_model`.
This package does not edit `main.py`, the YAML configurations, the
trainer, the optimizer, or the Flow Matching sampler.

## Language models

| YAML name | Architecture | Implementation |
| --- | --- | --- |
| `lstm_3l` | 3 layers, embedding 256, hidden 512 | torch.nn.LSTM; output projection for tied embeddings |
| `gpt2_mini` | 6 layers, width 384, 6 heads | Existing nanoGPT-style local implementation |
| `gpt2_small` | 12 layers, width 768, 12 heads | Existing nanoGPT-style local implementation |
| `llama_124m` | 12 layers, width 768, 12 heads, FFN 2048 | Transformers LlamaForCausalLM |
| `llama_350m` | 24 layers, width 1024, 16 heads, FFN 2688 | Transformers LlamaForCausalLM |

The original LSTM and GPT-2 presets remain available. The LSTM
implementation uses PyTorch's native recurrent layer and retains
the existing initialization. The 3-layer preset adds a 512-to-256
output projection when weight tying is enabled. The old equal-width
LSTM presets keep the same state-dict keys and outputs.

GPT-2 retains the existing PyTorch Linear/SDPA implementation.
nanoGPT is the architecture/training reference for OpenWebText,
not a claim of an exact source-code copy. The original OpenAI GPT-2
repository uses TensorFlow. The Llama models use the maintained
Hugging Face implementation rather than copying Meta's inference
code or reimplementing attention, RMSNorm, RoPE and SwiGLU.

Llama requires an optional Transformers installation. For the
repository's newer huggingface-hub dependency, use the 5.x series:

```bash
pip install "transformers>=5,<6"
```

This dependency is imported only when a Llama model is constructed.
The exact compatible version must be tested and pinned in the
training environment before language experiments begin.

All language models use the existing `[T, B] -> ([T, B, V], hidden)`
interface and return raw logits. The existing trainer computes
cross-entropy. Llama is constructed from `LlamaConfig`, without
downloading pretrained weights or tokenizers, and disables the
generation KV cache during training. The small Llama presets are
local configurations, not official Meta checkpoints.

With a vocabulary of 50,257 and tied embeddings, the actual GPT-2
parameter counts are 30,044,544 (context 256) and 124,439,808
(context 1024). The Llama preset counts are approximately 123.6M
and 350.4M by architecture calculation; verify them on the installed
library before reporting results. Vocabulary size is supplied by
the dataset. The language benchmark YAML remains disabled until
the training/data/optimizer integration is complete.

## Small diagnostic MLP

The default MLP is unchanged (256, 256, ReLU). The optional
`hidden_dims` and `activation` fields are now accepted by the
existing constructor and factory, so the 128-wide Softplus
diagnostic YAML is not silently ignored.

## Source attribution and licenses

The CIFAR model files cite the original architecture papers, the
direct SGDF repository, and AdaBelief's CIFAR experiments as an
upstream reference. SGDF's README acknowledges AdaBelief. This
is not a claim that every line was matched to an AdaBelief commit.

Existing DiT copyright and license comments are preserved. The
upstream DiT code is CC-BY-NC. The source upload did not contain
a root LICENSE file. Before publishing the combined repository,
preserve the applicable upstream license texts and notices:

- SGDF: https://github.com/ZPyAo0591/SGDF-Optimizer
- AdaBelief: https://github.com/juntang-zhuang/Adabelief-Optimizer
- TorchVision: https://github.com/pytorch/vision
- timm: https://github.com/huggingface/pytorch-image-models
- DiT: https://github.com/facebookresearch/DiT
- U-Net reference: https://github.com/g4vrel/CFM
- PyTorch examples: https://github.com/pytorch/examples
- nanoGPT: https://github.com/karpathy/nanoGPT
- Transformers: https://github.com/huggingface/transformers

## Validation

All Python files compile. The CPU tests verified separate CIFAR
and ImageNet CNN construction, ImageNet ResNet forward, local
CIFAR VGG/DenseNet forward, native ImageNet VGG/DenseNet construction
on the meta device, unchanged original LSTM/MLP initialization and
outputs, the new LSTM-3L forward/backward and tied projection,
GPT-2 forward/backward, and full-size GPT-2 parameter counts.
All 902 expanded training/replace-one configuration model names
in the available YAML archive, including deferred language cases,
resolve in the model mapping.

The runtime has torch 2.10.0 and torchvision 0.25.0. It does not
have timm or transformers, so real ViT, DiT and Llama forward tests
remain unrun. No full training or GPU benchmark was performed.
