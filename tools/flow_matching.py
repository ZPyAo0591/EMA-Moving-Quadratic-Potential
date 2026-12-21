import torch
from torchdiffeq import odeint


class FlowMatching:
    """Linear flow matching with data at t=0 and noise at t=1."""

    def __init__(self, *, rtol=1e-5, atol=1e-5):
        self.rtol = rtol
        self.atol = atol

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
        if noise is None:
            noise = torch.randn_like(x_start)
        if t is None:
            t = self.sample_t(x_start)
        x_t = self.q_sample(x_start, noise, t)
        target = self.compute_target(x_start, noise)
        prediction = self.forward_with_cfg(model, x_t, t, **(model_kwargs or {}))
        assert prediction.shape == target.shape
        return {"loss": criterion(prediction, target)}

    def forward_with_cfg(self, model, x, t_in, guidance_scale=None, **model_kwargs):
        """None or 1 uses a regular forward pass. CFG expects paired batch halves."""
        t = t_in.reshape(x.shape[0])
        output = model(x, t, **model_kwargs)
        if guidance_scale is None or guidance_scale == 1.0:
            return output
        if x.shape[0] == 0 or x.shape[0] % 2:
            raise ValueError("CFG requires equally sized conditional and unconditional halves")
        if callable(guidance_scale):
            guidance_scale = guidance_scale(t[0].item())
        cond, uncond = output.chunk(2, dim=0)
        guided = uncond + guidance_scale * (cond - uncond)
        return torch.cat((guided, guided), dim=0)

    @torch.no_grad()
    def ode_sample(
        self, model, noise, device, num_steps=50, solver="dopri5",
        *, guidance_scale=None, **model_kwargs
    ):
        """For CFG, duplicate the initial noise and order kwargs as cond, uncond."""
        timesteps = torch.linspace(1.0, 0.0, num_steps, device=device)

        def drift(time, x):
            t = time.to(x).expand(x.shape[0])
            return self.forward_with_cfg(model, x, t, guidance_scale, **model_kwargs)

        return odeint(drift, noise, timesteps, method=solver, rtol=self.rtol, atol=self.atol)[-1]

    def sample(
        self, model, noise, device, num_steps=50, solver="dopri5",
        *, guidance_scale=None, **model_kwargs
    ):
        return self.ode_sample(model, noise, device, num_steps, solver, guidance_scale=guidance_scale, **model_kwargs)