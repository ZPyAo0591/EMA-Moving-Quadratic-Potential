"""Optional training diagnostics, connected to Trainer's optimizer boundary."""
from copy import deepcopy
import math
import torch
from .base import HookContext, parameters, squared_distance
from .memory import MemoryHook


HOOKS = (
    "tracking", "potential", "spectrum", "prediction_ema", "risk_decomposition",
    "generalization_gap", "logit_norm", "secant",
)


class TrainingHooks:
    def __init__(self, args, model, emas, log, probe=None, state=None):
        self.names = set(args.hooks)
        self.log = log
        self.model = model
        self.emas = {ema.name: ema.ema_model for ema in emas}
        self.probe = probe
        self.memory = None
        self.previous = None
        self.previous_step = None
        self.window = None
        self.history = {}
        self.previous_lag = {}
        self.nonzero_frozen = {}
        representative = [e for e in emas if e.method == "constant"]
        default_ids = [e.name for e in emas if e.method in ("risk_minimax", "regret_minimax")]
        if representative:
            default_ids.append(min(representative, key=lambda e: abs(e.decay-.99)).name)
        requested = args.hook_emas or default_ids or list(self.emas)[:1]
        if requested == ["all"]:
            ids = list(self.emas)
        else:
            ids = []
            for name in requested:
                if name == "ours":
                    expanded = [n for n in ("risk_minimax", "regret_minimax") if n in self.emas]
                    if not expanded:
                        raise ValueError("Unknown hook EMA identifier")
                else:
                    expanded = [name]
                for item in expanded:
                    if item not in ids:
                        ids.append(item)
        if any(name not in self.emas for name in ids):
            raise ValueError("Unknown hook EMA identifier")
        if self.names & {"tracking", "potential", "spectrum", "prediction_ema", "risk_decomposition"}:
            if not ids:
                raise ValueError("Selected hooks require at least one EMA")
            self.memory = MemoryHook(ids, reduction_dtype=torch.float64)
            self.history = {name: [] for name in ids}
            ctx = self.context(0, 0, {}, {})
            if state is None:
                self.memory.on_train_begin(ctx)
            else:
                self.memory.load_state_dict(state["memory"], ctx)
                self.history = deepcopy(state.get("history", self.history))
        if state is not None:
            self.previous_lag = state.get("previous_lag", {})
            self.nonzero_frozen = state.get("nonzero_frozen", {})
            self.previous = state.get("previous")
            self.previous_step = state.get("previous_step")
        self.ids = ids
        self.windows = args.protocol.get("prediction_windows", {})
        if self.names & {"prediction_ema", "risk_decomposition"}:
            if self.probe is None or args.task != "classification":
                raise ValueError("Prediction windows require a fixed classification probe")
            self.window_length = int(self.windows.get("steps", 512))
            self.window_starts = {int(float(f) * args.planned_steps) for f in self.windows.get("start_fractions", [0.1, 0.5, 0.9])}
            if self.window_length < 1:
                raise ValueError("Invalid prediction window length")
            self.window_starts = {s for s in self.window_starts if s + self.window_length <= args.planned_steps}
            starts = sorted(self.window_starts)
            if any(b-a < self.window_length for a,b in zip(starts,starts[1:])):
                raise ValueError("Prediction windows must not overlap")
            if state is not None and state.get("window"):
                w = state["window"]
                self.window = self._new_window(w["start"])
                self.window["count"] = w["count"]
                self.window["buffers"] = {k: v.to(self.probe[0].device) for k, v in w["buffers"].items()}
                for key in self.ids:
                    self.window["models"][key].load_state_dict(w["models"][key])
                self.window["logits"] = {k: v.to(self.probe[0].device) for k, v in w["logits"].items()}
                self.window["risk"] = w["risk"]

    def context(self, step, epoch, betas, payload):
        return HookContext(self.model, self.emas, betas, step, epoch, payload)

    def before(self, step, epoch):
        if self.memory:
            self.memory.before_optimizer_step(self.context(step, epoch, {}, {}))
        if self.names & {"prediction_ema", "risk_decomposition"} and step in self.window_starts and self.window is None:
            self.window = self._new_window(step)

    def after_optimizer(self, step, epoch):
        if self.memory:
            self.memory.after_optimizer_step(self.context(step, epoch, {}, {}))

    def after_ema(self, step, epoch, betas, lr, count, epoch_step):
        if self.memory:
            rows = self.memory.after_ema_update(self.context(step, epoch, betas, dict(epoch_step=epoch_step, examples_or_tokens=count)))
            for row in rows:
                self.history[row["ema_id"]].append(row["beta"])
                row["lr"] = lr
                key = row["ema_id"]
                row["center_injection"] = row["moving_pre"] - self.previous_lag.get(key, 0.)
                row["dissipation"] = row["moving_pre"] - row["moving_post"]
                self.previous_lag[key] = row["moving_post"]
                self.nonzero_frozen[key] = self.nonzero_frozen.get(key, False) or (row["beta"] == 1 and row["update_sq"] > 0)
                if row["beta"] == 0:
                    self.nonzero_frozen[key] = False
                row["weight_sq_mass_noninitial"] = max(0., row["weight_sq_mass"] - row["initial_retention"] ** 2)
                self.log.append("hook", **row)
        if self.window is not None:
            self._update_window(step, betas)

    def skipped(self, step, epoch):
        if self.memory:
            self.memory.on_step_skipped(self.context(step, epoch, {}, {}))

    @torch.no_grad()
    def _predict(self, model, buffers=None, param=None):
        if self.probe is None:
            raise ValueError("Probe is not available")
        model = model.module if hasattr(model, "module") else model
        was_training = model.training
        model.eval()
        try:
            if buffers is None and param is None:
                return model(self.probe[0]).double()
            from torch.func import functional_call
            ps = dict(model.named_parameters()) if param is None else param
            bs = dict(model.named_buffers()) if buffers is None else buffers
            return functional_call(model, (ps, bs), (self.probe[0],)).double()
        finally:
            model.train(was_training)

    @torch.no_grad()
    def _new_window(self, step):
        online = self.model.module if hasattr(self.model, "module") else self.model
        buffers = {k: v.detach().clone() for k, v in online.named_buffers()}
        logits = self._predict(online, buffers)
        risk = torch.nn.functional.cross_entropy(logits, self.probe[1]).item()
        return dict(start=step, count=0, buffers=buffers,
                    models={key: deepcopy(online).eval().requires_grad_(False) for key in self.ids},
                    logits={key: logits.clone() for key in self.ids}, risk={key: risk for key in self.ids})

    @torch.no_grad()
    def _update_window(self, step, betas):
        w = self.window
        if step <= w["start"]:
            return
        online = self.model.module if hasattr(self.model, "module") else self.model
        logits = self._predict(online, w["buffers"])
        risk = torch.nn.functional.cross_entropy(logits, self.probe[1]).item()
        first_param = next(online.parameters(), None)
        is_xla = first_param is not None and first_param.device.type == "xla"
        for key in self.ids:
            beta = betas[key]
            rate = 1 - beta
            rate_tensor = torch.tensor(rate, device="cpu", dtype=torch.float32).to(first_param.device) if is_xla else None
            for a, p in zip(w["models"][key].parameters(), online.parameters(), strict=True):
                a.lerp_(p, rate_tensor.to(a.dtype) if is_xla else rate)
            w["logits"][key].lerp_(logits, rate_tensor.to(w["logits"][key].dtype) if is_xla else rate)
            w["risk"][key] = beta * w["risk"][key] + rate * risk
        w["count"] += 1
        if w["count"] != self.window_length:
            return
        for key in self.ids:
            pred = self._predict(w["models"][key], w["buffers"])
            ensemble = torch.nn.functional.cross_entropy(w["logits"][key], self.probe[1]).item()
            weight = torch.nn.functional.cross_entropy(pred, self.probe[1]).item()
            A, J, P = weight - ensemble, w["risk"][key] - ensemble, w["risk"][key] - risk
            self.log.append("prediction", step=step, start_step=w["start"], ema_id=key,
                            error_sq=(pred-w["logits"][key]).square().sum(-1).mean().item(),
                            A=A, J=J, P=P, risk_change=weight-risk, residual=weight-risk-(A-J+P),
                            n_probe=len(self.probe[1]))
        self.window = None

    @torch.no_grad()
    def on_eval(self, step):
        if "secant" in self.names and self.probe is not None:
            online = self.model.module if hasattr(self.model, "module") else self.model
            params = parameters(online)
            # Both predictions use the same current buffers. This is a sampled
            # empirical secant, not a global lower/upper Lipschitz certificate.
            buffers = {k: v.detach().clone() for k, v in online.named_buffers()}
            if self.previous is not None and self.previous_step != step:
                old = {k: v.to(params[k].device) for k, v in self.previous.items()}
                distance = squared_distance(params, old, dtype=torch.float64, block_size=1_048_576)
                diff = self._predict(online, buffers) - self._predict(online, buffers, old)
                numerator = diff.square().sum(-1).mean().item()
                self.log.append("secant", step_i=self.previous_step, step_j=step,
                                prediction_sq=numerator, parameter_sq=distance,
                                ratio=numerator/distance if distance > 0 else float("nan"),
                                n_probe=len(self.probe[1]), buffer_policy="fixed_current")
            self.previous = {k: v.detach().cpu().clone() for k, v in params.items()}
            self.previous_step = step
        if "spectrum" in self.names and self.memory:
            self._spectrum(step)

    def _spectrum(self, step):
        import numpy as np
        from scipy.linalg import eigh_tridiagonal
        for key in self.ids:
            if self.nonzero_frozen.get(key, False):
                continue
            beta = np.asarray(self.history[key], dtype=np.float64)
            zero = np.flatnonzero(beta == 0)
            beta = beta[zero[-1]+1:] if len(zero) else beta
            # Algorithm 1's zero-LR freezes have zero actual increments.
            # For arbitrary freeze schedules with nonzero increments this reduction is invalid.
            beta = beta[beta < 1]
            if not len(beta):
                continue
            eta = np.sqrt(beta[:-1] * (1-beta[1:]) / (1-beta[:-1]))
            diag = np.r_[1., 1+eta**2]
            if len(beta) == 1:
                lo = hi = 1.
            else:
                lo = float(eigh_tridiagonal(diag, -eta, select="i", select_range=(0,0), eigvals_only=True)[0])
                hi = float(eigh_tridiagonal(diag, -eta, select="i", select_range=(len(beta)-1,len(beta)-1), eigvals_only=True)[0])
            # Algebraic norm bounds; floating-point evaluation is not interval arithmetic.
            row = col = maxrow = maxcol = 1.
            for e in eta:
                row = 1+e*row; maxrow=max(maxrow,row)
            for e in eta[::-1]:
                col = 1+e*col; maxcol=max(maxcol,col)
            upper=maxrow*maxcol
            lower=1/(1+float(eta.max(initial=0)))**2
            s=self.memory.state[key]; V=2*s["potential"]; E=s["energy"]
            self.log.append("spectrum", step=step, ema_id=key, active_steps=len(beta),
                            lambda_min=1/hi if hi>0 else float("nan"), lambda_max=1/lo if lo>0 else float("nan"),
                            lambda_lower=lower, lambda_upper=upper, covariance_trace=V, spectral_energy=E,
                            tightness=V*lo/E if E>0 and lo>0 else float("nan"),
                            interval_low=V/(upper*E) if E>0 and math.isfinite(upper) else float("nan"),
                            interval_high=V/(lower*E) if E>0 else float("nan"))

    def state_dict(self):
        w = self.window
        window = None if w is None else dict(start=w["start"], count=w["count"], buffers=w["buffers"],
                            models={k: m.state_dict() for k, m in w["models"].items()}, logits=w["logits"], risk=w["risk"])
        return dict(memory=self.memory.state_dict() if self.memory else None, history=self.history,
                    previous=self.previous, previous_step=self.previous_step, window=window,
                    previous_lag=self.previous_lag, nonzero_frozen=self.nonzero_frozen)
