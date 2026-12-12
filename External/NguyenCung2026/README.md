# Nguyen-Cung & Nguyen (2026)

Formalization of the real-valued specialization of Theorem 1 and Corollary 6 from:

> Nguyen-Cung & Nguyen (2026), *Algorithmic Stability I: Concentration in Hilbert Space* (arXiv:2611.39677),

used in Theorem D.6 of the EMA paper.

| Module | Content |
| --- | --- |
| `HoeffdingOps.lean` | Product-space operator calculus |
| `StabilityRiesz.lean` | Riesz operators and reconstruction |
| `VariationalDecomposition.lean` | Variational decomposition (Lemma 4) |
| `StabilityWeakType.lean` | L² and weak-type estimates (Lemmas 3 and 5) |
| `StabilityInterpolation.lean` | Interpolation (Lemma 6) |
| `StabilityMoment.lean` | Theorem 1: `EMA.stability_moment`, `EMA.stability_tail` |
| `Bernstein.lean` | Supporting Bernstein bound |
| `Corollary6.lean` | `EMA.StabilityConcentration`, `EMA.pDelta`, and Corollary 6 (`EMA.stabilityConcentration_holds`) |

## Building

From the repository root:

```bash
lake build +External
lake env lean Verification/ExternalAxiomAudit.lean
```

This library depends only on Mathlib and `Shared/` (no `EMA/` modules are imported). Declarations remain in the `EMA` namespace; the downstream applications (`EMA.exposure_joint_bound`, `EMA.explicit_minibatch_rate`) live in `EMA/Generalization/StabilityConcentration.lean`.
