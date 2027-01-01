import torch
from torch import nn


class Loss(nn.Module):
    def __init__(self, name, label_smoothing=0.0, *, task, flow_matching, class_cond):
        super().__init__()
        self.task = task
        self.flow_matching = flow_matching
        self.class_cond = class_cond

        if name == "cross_entropy":
            self.criterion = nn.CrossEntropyLoss(label_smoothing=label_smoothing)
        elif name == "mse":
            self.criterion = nn.MSELoss()
        else:
            raise ValueError(f"Unsupported loss: {name!r}")

    def get_output_and_target(self, model, inputs, targets, hidden=None):
        if self.task == "generation":
            inputs = self.flow_matching.prepare_inputs(inputs)
            t = self.flow_matching.sample_t(inputs)
            noise = torch.randn_like(inputs)
            x_t = self.flow_matching.q_sample(inputs, noise, t)
            model_kwargs = {}
            if self.class_cond:
                model_kwargs["y"] = targets.to(inputs.device, non_blocking=True)
            output = model(x_t, t, **model_kwargs)
            target = self.flow_matching.compute_target(inputs, noise)
            return output, target, hidden

        targets = targets.to(inputs.device, non_blocking=True)
        if self.task == "language":
            output, hidden = model(inputs, hidden)
            return output.reshape(-1, output.size(-1)), targets.reshape(-1), hidden

        return model(inputs), targets, hidden

    def forward(self, output, target):
        return self.criterion(output, target)