from types import SimpleNamespace

from . import classification
from .classification import LeNet, MLP, ViT_B, ViT_H, ViT_L, ViT_S, ViT_Tiny
from .generation import DiT, UNet
from .generation.dit import DiT_models
from .generation.unet import UNet_models
from .language import GPT2, LSTM
from .language.gpt2 import GPT2_models
from .language.lstm import LSTM_models


_INPUT_SIZE_MODELS = {"mlp": MLP, "lenet": LeNet}
_CNN_MODELS = {
    "resnet18": classification.ResNet18,
    "resnet34": classification.ResNet34,
    "resnet50": classification.ResNet50,
    "resnet101": classification.ResNet101,
    "resnet152": classification.ResNet152,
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

# CLI options and the original dimensions used in saved runs.
TASK_MODELS = {
    "classification": (*_INPUT_SIZE_MODELS, *_CNN_MODELS, *VIT_VARIANTS),
    "generation": (*_UNET_FACTORIES, *_DIT_FACTORIES),
    "language": (*_LSTM_FACTORIES, *_GPT2_FACTORIES),
}
MODEL_CONSTRUCTORS = {
    **_INPUT_SIZE_MODELS, **_CNN_MODELS, **VIT_VARIANTS,
    **_UNET_FACTORIES, **_DIT_FACTORIES, **_LSTM_FACTORIES, **_GPT2_FACTORIES,
}
DIT_DEFAULTS = {"dit_hidden_size": 192, "dit_depth": 6, "dit_num_heads": 3}
_DIT_PRESETS = {
    "dit_s": (384, 12, 6), "dit_b": (768, 12, 12), "dit_l": (1024, 24, 16), "dit_xl": (1152, 28, 16),
}


def canonical_model_name(name):
    name = name.lower().replace("-", "_")
    aliases = {
        "densenet_cifar": "densenet121_k12",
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


def checkpoint_model_config(config):
    name = canonical_model_name(config["model"])
    defaults = dit_config(SimpleNamespace(model=name))
    return {**defaults, "vit_patch_size": config.get("patch_size", 4),
            "dit_patch_size": config.get("patch_size", 4), **config, "model": name}


def build_model(args, channels, num_classes, image_size=None):
    name = canonical_model_name(args.model)
    image_args = {} if image_size is None else {"image_size": image_size}
    if name in _UNET_FACTORIES:
        class_cond = getattr(args, "class_cond", False)
        return _UNET_FACTORIES[name](in_channels=channels, num_classes=num_classes if class_cond else 0,
                                     drop_label_prob=getattr(args, "drop_label_prob", 0.1) if class_cond else 0.0, **image_args)
    if name in _DIT_FACTORIES:
        model_args = {
            "in_channels": channels, "patch_size": getattr(args, "dit_patch_size", getattr(args, "patch_size", 2)),
            "num_classes": num_classes if getattr(args, "class_cond", False) else 1,
            "class_dropout_prob": getattr(args, "drop_label_prob", 0.1) if getattr(args, "class_cond", False) else 0.0,
            **image_args,
        }
        config = dit_config(args)
        if name == "dit":
            model_args.update(hidden_size=config["dit_hidden_size"], depth=config["dit_depth"], num_heads=config["dit_num_heads"])
        return _DIT_FACTORIES[name](**model_args)
    if name in _LSTM_FACTORIES:
        model_args = {"tie_weights": getattr(args, "tie_weights", False)}
        dropout = getattr(args, "dropout", None)
        if dropout is not None:
            model_args["dropout"] = dropout
        if name == "lstm":
            model_args.update(ninp=args.emsize, nhid=args.nhid, nlayers=args.nlayers)
        return _LSTM_FACTORIES[name](num_classes, **model_args)
    if name in _GPT2_FACTORIES:
        model_args = {
            "block_size": getattr(args, "block_size", 1024),
            "tie_weights": getattr(args, "tie_weights", False),
        }
        dropout = getattr(args, "dropout", None)
        if dropout is not None:
            model_args["dropout"] = dropout
        if name == "gpt2":
            model_args.update(n_layer=args.n_layer, n_head=args.n_head, n_embd=args.n_embd)
        return _GPT2_FACTORIES[name](num_classes, **model_args)
    if name in _INPUT_SIZE_MODELS:
        return _INPUT_SIZE_MODELS[name](image_size=image_size, in_channels=channels, num_classes=num_classes)
    if name in VIT_VARIANTS:
        return VIT_VARIANTS[name](
            image_size=image_size, in_channels=channels, num_classes=num_classes, patch_size=getattr(args, "vit_patch_size", getattr(args, "patch_size", 2)),
        )
    if name in _CNN_MODELS:
        return _CNN_MODELS[name](num_classes=num_classes, in_channels=channels)
    raise ValueError(f"Unknown model: {args.model}")
