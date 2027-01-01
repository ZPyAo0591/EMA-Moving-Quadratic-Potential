from types import SimpleNamespace

from . import classification
from .layers import ACTIVATIONS, NORMS, replace_activation
from .classification import LeNet, MLP, ViT_B, ViT_H, ViT_L, ViT_S, ViT_Tiny
from .generation import DiT, UNet
from .generation.dit import DiT_models
from .generation.unet import UNet_models
from .language import GPT2, LSTM, Llama
from .language.gpt2 import GPT2_models
from .language.lstm import LSTM_models
from .language.llama import Llama_models


_INPUT_SIZE_MODELS = {"mlp": MLP, "lenet": LeNet}
_CNN_MODELS = {
    "resnet18": classification.ResNet18,
    "resnet34": classification.ResNet34,
    "resnet50": classification.ResNet50,
    "resnet101": classification.ResNet101,
    "resnet152": classification.ResNet152,
    "convnext_tiny": classification.ConvNeXt_Tiny,
    "densenet121": classification.DenseNet121,
    "densenet121_k12": classification.DenseNet121K12,
    "densenet161": classification.DenseNet161,
    "densenet169": classification.DenseNet169,
    "densenet201": classification.DenseNet201,
    "vgg11": classification.vgg11,
    "vgg11_bn": classification.vgg11_bn,
    "vgg13": classification.vgg13,
    "vgg13_bn": classification.vgg13_bn,
    "vgg16": classification.vgg16,
    "vgg16_bn": classification.vgg16_bn,
    "vgg19": classification.vgg19,
    "vgg19_bn": classification.vgg19_bn,
}
VIT_VARIANTS = {
    "vit_tiny": ViT_Tiny, "vit_small": ViT_S, "vit_base": ViT_B, "vit_large": ViT_L, "vit_huge": ViT_H,
}

_UNET_FACTORIES = {"unet": UNet, **{name.lower().replace("-", "_"): model for name, model in UNet_models.items()}}
_DIT_FACTORIES = {"dit": DiT, **{name.lower().replace("-", "_"): model for name, model in DiT_models.items()}}
_LSTM_FACTORIES = {"lstm": LSTM, **{name.lower().replace("-", "_"): model for name, model in LSTM_models.items()}}
_GPT2_FACTORIES = {"gpt2": GPT2, **{name.lower().replace("-", "_"): model for name, model in GPT2_models.items()}}

_LLAMA_FACTORIES = {"llama": Llama, **{name.lower().replace("-", "_"): model for name, model in Llama_models.items()}}

# CLI options and the original dimensions used in saved runs.
TASK_MODELS = {
    "classification": (*_INPUT_SIZE_MODELS, *_CNN_MODELS, *VIT_VARIANTS),
    "generation": (*_UNET_FACTORIES, *_DIT_FACTORIES),
    "language": (*_LSTM_FACTORIES, *_GPT2_FACTORIES, *_LLAMA_FACTORIES),
}
MODEL_CONSTRUCTORS = {
    **_INPUT_SIZE_MODELS, **_CNN_MODELS, **VIT_VARIANTS,
    **_UNET_FACTORIES, **_DIT_FACTORIES, **_LSTM_FACTORIES, **_GPT2_FACTORIES, **_LLAMA_FACTORIES,
}
DIT_DEFAULTS = {"dit_hidden_size": 192, "dit_depth": 6, "dit_num_heads": 3}
_DIT_PRESETS = {
    "dit_s": (384, 12, 6), "dit_b": (768, 12, 12), "dit_l": (1024, 24, 16), "dit_xl": (1152, 28, 16),
}


def canonical_model_name(name):
    name = name.lower().replace("-", "_")
    aliases = {
        "densenet_cifar": "densenet121_k12",
        "convnext_t": "convnext_tiny",
        "vit_s": "vit_small", "vit_b": "vit_base", "vit_l": "vit_large", "vit_h": "vit_huge", "vit_ti": "vit_tiny",
    }
    return aliases.get(name, name)


def dit_config(args):
    name = canonical_model_name(args.model)
    preset = _DIT_PRESETS.get(name)
    config = DIT_DEFAULTS.copy()
    if preset is not None:
        width, depth, heads = preset
        config.update(dit_hidden_size=width, dit_depth=depth, dit_num_heads=heads)
    for key, default in config.items():
        value = getattr(args, key, None)
        if value is None:
            continue
        if preset is not None and value != default:
            raise ValueError(f"--{key} is fixed for {name}; use --model dit to customize it")
        config[key] = value
    return config



def _option(args, name, default=None):
    value = getattr(args, name, None)
    return default if value is None else value


def _stem(args, image_size):
    default = "imagenet" if getattr(args, "dataset", None) == "imagenet" else "cifar"
    stem = _option(args, "stem", default)
    if stem not in ("cifar", "imagenet"):
        raise ValueError(f"Unknown stem: {stem}")
    return stem


def checkpoint_model_config(config):
    name = canonical_model_name(config["model"])
    args = SimpleNamespace(**config)
    defaults = dit_config(SimpleNamespace(model=name))
    patch = config.get("patch_size")
    default_vit_patch = 16 if _stem(args, config.get("image_size")) == "imagenet" else 4
    return {
        **defaults, **config, "model": name,
        "vit_patch_size": _option(args, "vit_patch_size", patch or default_vit_patch),
        "dit_patch_size": _option(args, "dit_patch_size", patch or 2),
    }


def build_model(args, channels=None, num_classes=None, image_size=None):
    """Build a model from training args or explicit dataset metadata."""
    name = canonical_model_name(args.model)
    if name not in MODEL_CONSTRUCTORS:
        raise ValueError(f"Unknown model: {args.model}")
    task = getattr(args, "task", None)
    if task is not None and name not in TASK_MODELS.get(task, ()):
        raise ValueError(f"{name} does not support {task}")
    if getattr(args, "pretrained", False):
        raise ValueError("EMA benchmarks use models initialized from scratch")

    activation = getattr(args, "activation", None)
    norm = getattr(args, "norm", None)
    if activation is not None and activation not in ACTIVATIONS:
        raise ValueError(f"Unknown activation: {activation}")
    if norm is not None and norm not in NORMS:
        raise ValueError(f"Unknown normalization: {norm}")
    if norm is not None and name not in (*VIT_VARIANTS, *_DIT_FACTORIES, *_GPT2_FACTORIES, *_LLAMA_FACTORIES):
        raise ValueError("norm is supported by ViT, DiT, GPT-2 and Llama")
    if getattr(args, "spectral_norm", False) and name not in _INPUT_SIZE_MODELS:
        raise ValueError("spectral_norm is a small-model diagnostic (MLP and LeNet)")
    if getattr(args, "qk_norm", False) and name not in (*VIT_VARIANTS, *_DIT_FACTORIES, *_GPT2_FACTORIES, *_LLAMA_FACTORIES):
        raise ValueError("qk_norm is supported by ViT, DiT, GPT-2 and Llama")

    language = name in TASK_MODELS["language"]
    if num_classes is None:
        num_classes = getattr(args, "ntoken" if language else "num_classes", None)
    unconditional = name in TASK_MODELS["generation"] and not getattr(args, "class_cond", False)
    if unconditional and num_classes is None:
        num_classes = 0
    if num_classes is None or num_classes < 0 or (num_classes == 0 and not unconditional):
        raise ValueError("num_classes or ntoken must be positive for conditional models")
    if channels is None:
        channels = getattr(args, "in_chans", None)
    if not language and (channels is None or channels < 1):
        raise ValueError("in_chans must be positive")
    if image_size is None:
        image_size = getattr(args, "image_size", None)
    image_args = {} if image_size is None else {"image_size": image_size}

    if name in _UNET_FACTORIES:
        class_cond = getattr(args, "class_cond", False)
        options = {
            "in_channels": channels,
            "activation": activation,
            "num_classes": num_classes if class_cond else 0,
            "drop_label_prob": _option(args, "drop_label_prob", 0.1) if class_cond else 0.0,
            **image_args,
        }
        for key in ("model_channels", "channel_mult", "attention_levels", "groups", "num_heads", "dropout"):
            value = getattr(args, key, None)
            if value is not None:
                options[key] = value
        return _UNET_FACTORIES[name](**options)

    if name in _DIT_FACTORIES:
        class_cond = getattr(args, "class_cond", False)
        options = {
            "in_channels": channels,
            "activation": activation,
            "patch_size": _option(args, "dit_patch_size", _option(args, "patch_size", 2)),
            "num_classes": num_classes if class_cond else 1,
            "class_dropout_prob": _option(args, "class_dropout_prob", _option(args, "drop_label_prob", 0.1)) if class_cond else 0.0,
            "qk_norm": _option(args, "qk_norm", False),
            "norm": norm,
            **image_args,
        }
        config = dit_config(args)
        if name == "dit":
            options.update(hidden_size=config["dit_hidden_size"], depth=config["dit_depth"], num_heads=config["dit_num_heads"])
        return _DIT_FACTORIES[name](**options)

    if name in _LSTM_FACTORIES:
        options = {"tie_weights": _option(args, "tie_weights", name == "lstm_3l"), "activation": activation}
        dropout = getattr(args, "dropout", None)
        if dropout is not None:
            options["dropout"] = dropout
        if name == "lstm":
            options.update(ninp=args.emsize, nhid=args.nhid, nlayers=args.nlayers)
        return _LSTM_FACTORIES[name](num_classes, **options)

    if name in _GPT2_FACTORIES:
        options = {
            "block_size": _option(args, "block_size", 1024),
            "activation": activation,
            "norm": norm,
            "tie_weights": _option(args, "tie_weights", False),
            "qk_norm": _option(args, "qk_norm", False),
        }
        dropout = getattr(args, "dropout", None)
        if dropout is not None:
            options["dropout"] = dropout
        if name == "gpt2":
            options.update(n_layer=args.n_layer, n_head=args.n_head, n_embd=args.n_embd)
        return _GPT2_FACTORIES[name](num_classes, **options)

    if name in _LLAMA_FACTORIES:
        options = {
            "block_size": _option(args, "block_size", 1024),
            "activation": activation,
            "norm": norm,
            "dropout": _option(args, "dropout", 0.0),
            "tie_weights": _option(args, "tie_weights", True),
            "qk_norm": _option(args, "qk_norm", False),
        }
        if name == "llama":
            options.update(n_layer=args.n_layer, n_head=args.n_head, n_embd=args.n_embd,
                           intermediate_size=args.intermediate_size)
        return _LLAMA_FACTORIES[name](num_classes, **options)

    if name in _INPUT_SIZE_MODELS:
        options = {"image_size": image_size, "in_channels": channels, "num_classes": num_classes}
        options.update(activation=activation,
                       spectral_norm=_option(args, "spectral_norm", False))
        if name == "mlp":
            options["hidden_dims"] = _option(args, "hidden_dims", (256, 256))
        else:
            options["pool"] = _option(args, "pool", "max")
        return _INPUT_SIZE_MODELS[name](**options)

    stem = _stem(args, image_size)
    if name in VIT_VARIANTS:
        return VIT_VARIANTS[name](
            image_size=image_size, in_channels=channels, num_classes=num_classes,
            patch_size=_option(args, "vit_patch_size", _option(args, "patch_size", 16 if stem == "imagenet" else 4)),
            dropout=_option(args, "dropout", 0.0),
            drop_path=_option(args, "drop_path", 0.0),
            qk_norm=_option(args, "qk_norm", False),
            activation=activation, norm=norm,
        )

    if name == "convnext_tiny":
        return classification.ConvNeXt_Tiny(
            in_channels=channels, num_classes=num_classes, stem=stem,
            drop_path=_option(args, "drop_path", 0.1), activation=activation,
        )

    # Local CNN constructors always remain CIFAR models. For the existing
    # YAML factory interface, load standard ImageNet CNNs directly from torchvision.
    # No separate ImageNet backbone file is needed.
    # Implementation: https://github.com/pytorch/vision/tree/main/torchvision/models
    if stem == "imagenet":
        from torchvision import models

        if name == "densenet121_k12":
            raise ValueError("densenet121_k12 is a CIFAR-only preset")
        if channels != 3:
            raise ValueError("Standard ImageNet CNNs require three input channels")
        model = getattr(models, name)(weights=None, num_classes=num_classes)
        if activation is not None and name.startswith("densenet"):
            from .classification.densenet import ImageNetDenseNet
            return ImageNetDenseNet(model, activation)
        return replace_activation(model, activation)

    return _CNN_MODELS[name](num_classes=num_classes, in_channels=channels, activation=activation)
