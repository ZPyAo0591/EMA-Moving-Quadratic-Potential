# External literature formalization

## Nguyen-Cung & Nguyen (2026)

*Algorithmic Stability I: Concentration in Hilbert Space*, cited in Theorem D.6 of the EMA paper (reference `nguyencung2026algorithmic` in the manuscript; arXiv:2611.39677).

This library formalizes the real-valued specialization used by the EMA paper, not the entire external paper or its full Hilbert-space generality.

| Module | Content |
| --- | --- |
| `HoeffdingOps.lean` | Product-space operator calculus |
| `StabilityRiesz.lean` | Riesz operators and reconstruction |
| `VariationalDecomposition.lean` | Variational decomposition (Lemma 4) |
| `StabilityWeakType.lean` | L² and weak-type estimates (Lemmas 3 and 5) |
| `StabilityInterpolation.lean` | Interpolation (Lemma 6) |
| `StabilityMoment.lean` | Theorem 1: `EMA.stability_moment`, `EMA.stability_tail` |
| `Bernstein.lean` | Supporting Bernstein bound |
| `Corollary6.lean` | Statement `EMA.StabilityConcentration`, constant `EMA.pDelta`, and Corollary 6: `EMA.stabilityConcentration_holds` |

The umbrella module is `External/NguyenCung2026.lean`, exposed through `External.lean`. From the project root:

```bash
lake build +External
lake env lean Verification/ExternalAxiomAudit.lean
```

Only Mathlib and the shared prerequisites in `Shared/` are needed. No `EMA/` paper module is imported by this library. The original `EMA` declaration namespace is intentionally retained to preserve the existing registry and audit identifiers. The EMA applications (`EMA.exposure_joint_bound`, `EMA.explicit_minibatch_rate`) remain in `EMA/Generalization/StabilityConcentration.lean`.

The shared prerequisites are reused by import, without duplicating their definitions or proofs. The [main README](../../README.md) explains the library boundaries and verification record. The original server audit predates this directory reorganization; rebuild to verify the current project.
