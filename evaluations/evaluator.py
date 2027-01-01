import torch
from operator import index
from torch.nn import functional as F
from tools import dist_util


class Evaluator:
    """Accumulate metrics for one task, one batch at a time."""

    def __init__(self, task, *, device="cpu"):
        if task not in ("classification", "language", "generation"):
            raise ValueError(f"Unknown evaluation task: {task!r}")

        self.task = task
        self._count = 0
        self._correct = 0
        self._loss_sum = 0.0

        if task == "generation":
            device = torch.device(device)
            if device.type == "xla":
                device = torch.device("cpu")
            elif device.type not in ("cpu", "cuda"):
                raise ValueError("FID requires a CPU, CUDA, or XLA device")

            from torchmetrics.image.fid import FrechetInceptionDistance

            # Keep Inception initialization from advancing the training RNG.
            with torch.random.fork_rng(devices=[]):
                self._fid = FrechetInceptionDistance(
                    feature=2048,
                    normalize=False,
                    reset_real_features=False,
                    antialias=False,
                    sync_on_compute=False,
                ).to(device)

    def prepare_fid_reference(self, loader, path, *, dataset, image_size):
        """Load or compute the full clean training-split reference once."""
        from .fid_cache import load_reference, reference_protocol, save_reference

        self._check_task("generation")
        protocol = reference_protocol(dataset, image_size, len(loader.dataset))
        if load_reference(self._fid, path, protocol):
            print(f"FID reference loaded: {path}")
            return
        for images in loader:
            self.update_fid(images, real=True)
        save_reference(self._fid, path, protocol)
        print(f"FID reference saved: {path}")

    @torch.no_grad()
    def update_classification(self, logits, targets):
        """Add logits [N, C] and integer class targets [N]."""
        self._check_task("classification")

        if logits.ndim != 2 or targets.shape != (logits.size(0),):
            raise ValueError("Expected logits [N, C] and targets [N]")
        if targets.dtype != torch.long:
            raise TypeError("Classification targets must have dtype torch.long")
        if targets.numel() == 0:
            return

        if logits.dtype in (torch.float16, torch.bfloat16):
            logits = logits.float()

        loss = F.cross_entropy(logits, targets, reduction="sum").item()
        correct = logits.argmax(dim=1).eq(targets).sum().item()

        self._loss_sum += loss
        self._correct += correct
        self._count += targets.numel()

    def update_language(self, loss, *, num_tokens):
        """Add mean token NLL and the number of tokens included in the mean."""
        self._check_task("language")

        num_tokens = index(num_tokens)
        if num_tokens < 0:
            raise ValueError("num_tokens must be nonnegative")
        if num_tokens == 0:
            return

        mean_loss = loss.detach().item() if torch.is_tensor(loss) else float(loss)
        self._loss_sum += mean_loss * num_tokens
        self._count += num_tokens

    @torch.no_grad()
    def update_fid(self, images, *, real):
        """Add real or generated images [N, C, H, W]."""
        self._check_task("generation")

        if images.ndim != 4 or images.size(1) not in (1, 3):
            raise ValueError("Expected images [N, C, H, W] with 1 or 3 channels")
        if images.size(0) == 0:
            return

        if images.is_floating_point():
            low, high = images.aminmax()
            if not ((low >= 0) & (high <= 1)).item():
                raise ValueError("Floating-point images must be in [0, 1]")
            images = images.float().mul(255).round().to(torch.uint8)
        elif images.dtype != torch.uint8:
            raise TypeError("Images must be floating point or uint8")

        if images.size(1) == 1:
            images = images.expand(-1, 3, -1, -1).contiguous()

        device = self._fid.device
        with dist_util.autocast(device, enabled=False):
            self._fid.update(images.to(device), real=real)

    @torch.no_grad()
    def compute(self):
        """Return the metrics accumulated so far."""
        if self.task == "generation":
            with dist_util.autocast(self._fid.device, enabled=False):
                return {"fid": self._fid.compute().item()}

        if self._count == 0:
            raise ValueError(f"No {self.task} data has been added")

        loss = self._loss_sum / self._count
        if self.task == "classification":
            return {"loss": loss, "top1": self._correct / self._count}

        perplexity = torch.tensor(loss, dtype=torch.float64).exp().item()
        return {"loss": loss, "perplexity": perplexity}

    def reset(self):
        """Start a new evaluation. FID keeps the real-image statistics."""
        if self.task == "generation":
            self._fid.reset()

        self._count = 0
        self._correct = 0
        self._loss_sum = 0.0

    def _check_task(self, expected):
        if self.task != expected:
            raise ValueError(f"Expected task {expected!r}, got {self.task!r}")