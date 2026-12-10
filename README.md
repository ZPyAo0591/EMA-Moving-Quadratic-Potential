# Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials — Lean 4 Formalization

This repository contains the Lean 4 formalization of all 31 numbered results (Appendices A–E) from:

> **Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials**

All results are formally proved without `sorry` or custom axioms (using only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`).

## Library Separation

To keep attribution clean, our paper's proofs and the independent formalization of an external cited corollary are organized into two separate Lake libraries:

- **`EMA/` (`lake build +EMA`)**: Contains **exclusively** the results of our paper. In `EMA/Generalization/ExposureHighProbability.lean`, the high-probability clauses of Theorem D.6 take the cited stability concentration result (`EMA.StabilityConcentration P N`) as an explicit hypothesis.
- **`External/NguyenCung2026/` (`lake build +External`)**: A standalone formalization of Corollary 6 (together with Lemmas 2–7 and Theorem 1) of Nguyen-Cung & Nguyen (2026), which discharges `StabilityConcentration P N` unconditionally and instantiates Theorem D.6 in `Corollary6.lean`.

## Toolchain

- **Lean**: `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Mathlib**: `v4.36.0` (pinned in `lake-manifest.json`)

## Building and Verifying

Fetch prebuilt Mathlib `.olean` caches and build:

```bash
lake exe cache get
lake build
```

Individual build targets:

```bash
lake build +EMA       # Our paper's library only (no external corollary proofs)
lake build +External  # Standalone verification of Nguyen-Cung & Nguyen (2026), Corollary 6
lake build +Main      # Full library + theorem index, statement checks, and #print axioms audit
```

## Repository Structure

```text
EMA.lean                  Root module for our paper's library
Main.lean                 Verification entry point (EMA + External + Verification/*)
EMA/
  Foundations/            Weights q_{T,t}, online/EMA dynamics, quadratic potentials,
                          and optimizer characterizations (SGD, Momentum, Adam, signSGD, Muon)
  Tracking/               EMA expansion, variational characterization, worst-case bounds,
                          potential evolution, and conditional update fluctuations
  Geometry/               Historical covariance Σ_T, update energy E_T, kernel K_T,
                          sharp spectral dispersion bounds, stochastic history, predictive memory
  Generalization/         Historical learning comparison, correlated history, potential stability,
                          sample propagation, dataset variance & Möbius inversion,
                          retained exposure bounds, and signed generalization transfer
  Auxiliary/              Weighted moments, conditional moments, martingales & Pinelis tail bound,
                          minibatch variance, McDiarmid bounded differences, Hoeffding tools
External/
  NguyenCung2026.lean     Umbrella module for the external corollary verification
  NguyenCung2026/         Standalone formalization of Nguyen-Cung & Nguyen (2026), Corollary 6
Verification/
  TheoremRegistry.lean    Elaboration checks (#check) for all main and supporting declarations
  StatementChecks.lean    Sanity checks on definitions and boundary conventions
  AxiomAudit.lean         Kernel axiom audit (#print axioms) across all main declarations
```

## Proposition-to-Code Correspondence

A complete one-to-one mapping between all 31 mathematical statements in Appendices A–E and their verbatim Lean 4 declarations is provided in [`PROPOSITION_MAP.md`](PROPOSITION_MAP.md) (which can be kept on `main` or placed on a dedicated documentation branch such as `docs/proposition-map`).
