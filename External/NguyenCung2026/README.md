# External Result Verification: Nguyen-Cung & Nguyen (2026), Corollary 6

This directory is kept separate from `EMA/` because it formalizes an external result cited in the proof of Theorem D.6 (Nguyen-Cung & Nguyen, 2026, Corollary 6, together with its supporting Lemmas 2–7 and Theorem 1), rather than a new result of our paper.

## Separation Design

- **`EMA/`** (`lake build +EMA`) contains **only** the results of our paper. In `EMA/Generalization/ExposureHighProbability.lean`, the high-probability clauses of Theorem D.6 are proved parametrically given the external stability concentration hypothesis `EMA.StabilityConcentration P N`.
- **`External/NguyenCung2026/`** (`lake build +External`) proves `EMA.stabilityConcentration_holds : StabilityConcentration P N` from scratch (using only Lean's standard axioms) and instantiates the unconditional corollaries `EMA.exposure_joint_bound` and `EMA.explicit_minibatch_rate` in `Corollary6.lean`.

## Modules

- `HoeffdingOps.lean` — Hoeffding operator calculus
- `Bernstein.lean` — Two-sided Bernstein inequality (Lemma 2)
- `StabilityRiesz.lean` — Riesz operator estimates and reconstruction (Lemmas 3 & 7)
- `VariationalDecomposition.lean` — Variational decomposition (Lemma 4)
- `StabilityWeakType.lean` — Weak-type estimate (Lemma 5)
- `StabilityInterpolation.lean` — Interpolation inequality (Lemma 6)
- `StabilityMoment.lean` — Moment and tail bounds (Theorem 1)
- `Corollary6.lean` — Corollary 6 (`stabilityConcentration_holds`) and instantiation of Theorem D.6
