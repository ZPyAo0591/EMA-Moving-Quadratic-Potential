"""Linear flow matching: data at t=0, noise at t=1.

Posterior sampling and SD-VAE decoding belong here, not in Trainer.
VAE: https://github.com/CompVis/stable-diffusion
Diffusers: https://github.com/huggingface/diffusers
SD-VAE: https://huggingface.co/stabilityai/sd-vae-ft-ema
Flow Matching: https://arxiv.org/abs/2210.02747
"""
import torch
from . import dist_util


FIXED_SOLVERS = ("euler", "midpoint", "heun2", "rk4")
SOLVERS = (*FIXED_SOLVERS, "dopri5")


def fixed_sample(drift, noise, num_steps, solver):
    """Fixed-grid integration from t=1 to t=0; Heun2 is explicit trapezoidal RK2."""
    if num_steps < 1 or solver not in FIXED_SOLVERS:
        raise ValueError("Use a positive step count and a fixed-step solver")
    x = noise
    h = -1.0 / num_steps
    for i in range(num_steps):
        t = (num_steps - i) / num_steps
        k1 = drift(t, x)
        if solver == "euler":
            x = x + h * k1
        elif solver == "midpoint":
            x = x + h * drift(t + h / 2, x + h * k1 / 2)
        elif solver == "heun2":
            k2 = drift((num_steps - i - 1) / num_steps, x + h * k1)
            x = x + (h / 2) * (k1 + k2)
        else:
            k2 = drift(t + h / 3, x + h * k1 / 3)
            k3 = drift(t + 2 * h / 3, x + h * (k2 - k1 / 3))
            k4 = drift((num_steps - i - 1) / num_steps, x + h * (k1 - k2 + k3))
            x = x + h * (k1 + 3 * k2 + 3 * k3 + k4) / 8
        dist_util.mark_step(x.device)
    return x


class FlowMatching:
    def __init__(self, *, rtol=1e-5, atol=1e-5, latent=False, latent_scale=1.0,
                 vae=None, vae_path=None, local_files_only=True, num_classes=None):
        self.rtol, self.atol = rtol, atol
        self.latent = bool(latent)
        if not latent_scale > 0:
            raise ValueError("latent_scale must be positive")
        self.latent_scale = latent_scale
        self.vae_path = vae_path or (f"stabilityai/sd-vae-ft-{vae}" if vae else None)
        self.local_files_only = local_files_only
        self.num_classes = num_classes
        self.vae = None

    def sample_from_latent(self, posterior, generator=None):
        if posterior.ndim != 4 or posterior.size(1) % 2:
            raise ValueError("Expected H5 posterior [B, 2*C, H, W] containing mean/std")
        with dist_util.autocast(posterior.device, enabled=False):
            mean, std = posterior.float().chunk(2, dim=1)
            if not torch.isfinite(posterior).all() or (std < 0).any():
                raise ValueError("Invalid VAE posterior mean/std")
            noise = torch.randn(mean.shape, device=mean.device, dtype=mean.dtype, generator=generator)
            return (mean + std * noise) * self.latent_scale

    def prepare_inputs(self, inputs, generator=None):
        return self.sample_from_latent(inputs, generator) if self.latent else inputs

    @torch.no_grad()
    def decode(self, samples):
        if not self.latent:
            return samples
        if self.vae is None:
            if self.vae_path is None:
                raise ValueError("Set --vae ema/mse or --vae_path to the exact VAE used to encode the H5 file")
            from diffusers.models import AutoencoderKL
            self.vae = AutoencoderKL.from_pretrained(self.vae_path, local_files_only=self.local_files_only)
            self.vae.eval().requires_grad_(False)
        self.vae.to(samples.device, dtype=torch.float32)
        with dist_util.autocast(samples.device, enabled=False):
            return self.vae.decode(samples.float() / self.latent_scale).sample

    def expand_t_like_x(self, t, x):
        if t.ndim == 0:
            t = t.expand(x.shape[0])
        return t.reshape(t.shape[0], *([1] * (x.ndim - 1))).to(x)

    def sample_t(self, x_start):
        return torch.rand(x_start.shape[0], device=x_start.device)

    def q_sample(self, x_start, noise, t):
        return torch.lerp(x_start, noise, self.expand_t_like_x(t, x_start))

    def compute_target(self, x_start, noise):
        return noise - x_start

    def training_losses(self, model, x_start, t=None, model_kwargs=None, noise=None, *, criterion):
        x_start = self.prepare_inputs(x_start)
        if noise is None:
            noise = torch.randn_like(x_start)
        if t is None:
            t = self.sample_t(x_start)
        x_t = self.q_sample(x_start, noise, t)
        prediction = model(x_t, t, **(model_kwargs or {}))
        return {"loss": criterion(prediction, self.compute_target(x_start, noise))}

    def forward_with_cfg(self, model, x, t_in, guidance_scale=None, **model_kwargs):
        """Legacy paired-half interface; guide all channels."""
        t = t_in.reshape(x.shape[0])
        output = model(x, t, **model_kwargs)
        scale = guidance_scale(t[0].item()) if callable(guidance_scale) else guidance_scale
        if scale is None or scale == 1.0:
            return output
        if x.shape[0] == 0 or x.shape[0] % 2:
            raise ValueError("CFG requires equally sized conditional/unconditional halves")
        cond, uncond = output.chunk(2, dim=0)
        guided = uncond + scale * (cond - uncond)
        return torch.cat((guided, guided), dim=0)

    @torch.no_grad()
    def sample(self, model, noise, device, num_steps=50, solver="heun2", *,
               guidance_scale=None, cfg_interval=None, decode=True, paired_cfg=False, **model_kwargs):
        """Sample one ordinary batch; CFG duplication is internal to each drift call.

        Set paired_cfg=True only for historical callers already supplying paired halves.
        Return pixel-space [-1,1]-convention images, or scaled latents if decode=False.
        """
        if num_steps < 1 or solver not in SOLVERS:
            raise ValueError(f"Use a positive step count and a supported solver: {SOLVERS}")
        device = torch.device(device)
        if noise.device.type != device.type or (device.index is not None and noise.device.index != device.index):
            raise ValueError("Sampling noise must be on the requested device")

        def drift(time, x):
            if torch.is_tensor(time):
                t = time.to(x).expand(x.shape[0])
                if callable(guidance_scale) or cfg_interval is not None:
                    time = time.item()
            else:
                t = torch.tensor(time, dtype=x.dtype, device="cpu").to(x.device).expand(x.shape[0])
            scale = guidance_scale(time) if callable(guidance_scale) else guidance_scale
            if cfg_interval is not None and not cfg_interval[0] <= time <= cfg_interval[1]:
                scale = 1.0
            if paired_cfg:
                return self.forward_with_cfg(model, x, t, scale, **model_kwargs)
            if scale is None or scale == 1.0:
                return model(x, t, **model_kwargs)
            y = model_kwargs.get("y")
            if y is None or self.num_classes is None:
                raise ValueError("CFG requires class labels and num_classes")
            # Only class conditioning is used in this repository.
            if set(model_kwargs) != {"y"}:
                raise ValueError("CFG currently supports class-label conditioning only")
            output = model(torch.cat((x, x)), torch.cat((t, t)),
                           y=torch.cat((y, torch.full_like(y, self.num_classes))))
            cond, uncond = output.chunk(2, dim=0)
            return uncond + scale * (cond - uncond)

        was_training = model.training
        model.eval()
        try:
            if solver in FIXED_SOLVERS:
                samples = fixed_sample(drift, noise, num_steps, solver)
            else:
                from torchdiffeq import odeint
                timesteps = torch.tensor([1.0, 0.0], device=device)
                samples = odeint(drift, noise, timesteps, method=solver,
                                 rtol=self.rtol, atol=self.atol)[-1]
        finally:
            model.train(was_training)
        return self.decode(samples) if decode else samples
