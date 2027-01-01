from copy import copy

import numpy as np


SAMPLING_MODES = ("rr", "wr")


class BoundedQuadratic:
    """IID uniform samples with loss l(w, z) = 0.5 * ||w - z||^2."""

    def __init__(self, N, dimension=5, low=-1.0, high=1.0, seed=2026):
        if not isinstance(N, int) or not isinstance(dimension, int) or min(N, dimension) < 1:
            raise ValueError("N and dimension must be positive integers")
        if not np.isfinite([low, high]).all() or low >= high:
            raise ValueError("Expected finite low < high")
        self.N = N
        self.dimension = dimension
        self.low, self.high = float(low), float(high)
        self.seed = seed
        self.samples = self.draw(N, seed)

    def draw(self, count, seed):
        return np.random.default_rng(seed).uniform(self.low, self.high, (count, self.dimension))

    def __len__(self):
        return self.N

    def __getitem__(self, index):
        return self.samples[index]

    def empirical_risk(self, w):
        return quadratic_loss(w, self.samples).mean()

    def population_risk(self, w):
        mean = (self.low + self.high) / 2
        variance = (self.high - self.low) ** 2 / 12
        return 0.5 * (np.square(np.asarray(w) - mean).sum(axis=-1) + self.dimension * variance)

    def generalization_gap(self, w):
        return self.population_risk(w) - self.empirical_risk(w)

    @property
    def loss_bound(self):
        # Valid when w belongs to the same box as the samples.
        return 0.5 * self.dimension * (self.high - self.low) ** 2

    def replace_one(self, index, seed):
        if not 0 <= index < self.N:
            raise IndexError(index)
        if seed == self.seed:
            raise ValueError("Use an independent replacement seed")
        other = copy(self)
        other.samples = self.samples.copy()
        other.samples[index] = self.draw(1, seed)[0]
        return other


def quadratic_loss(w, samples):
    return 0.5 * np.square(np.asarray(w) - samples).sum(axis=-1)


def quadratic_gradient(w, batch):
    return np.asarray(w) - np.asarray(batch).mean(axis=0)


def batch_indices(N, batch_size, rng, sampling="rr"):
    """One epoch of fixed-size batches; indices can be reused across datasets."""
    if N < 1 or batch_size < 1 or N % batch_size:
        raise ValueError("N must be positive and divisible by batch_size")
    if sampling == "rr":
        indices = rng.permutation(N)
    elif sampling == "wr":
        indices = rng.integers(0, N, size=N)
    else:
        raise ValueError(f"Unsupported sampling: {sampling!r}")
    return indices.reshape(-1, batch_size)
