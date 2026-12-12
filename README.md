<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Lean 4 Formalization</strong></p>

<p>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean%204-v4.36.0-blue?style=flat-square" alt="Lean 4 v4.36.0" /></a>
  <a href="lakefile.toml"><img src="https://img.shields.io/badge/Mathlib-v4.36.0-informational?style=flat-square" alt="Mathlib v4.36.0" /></a>
  <a href="Verification/TheoremRegistry.lean"><img src="https://img.shields.io/badge/Results-31%20%2F%2031%20Verified-brightgreen?style=flat-square" alt="31/31 Verified" /></a>
  <a href="Verification/AxiomAudit.lean"><img src="https://img.shields.io/badge/sorry-0-success?style=flat-square" alt="Zero Sorry Dependencies" /></a>
  <a href="Verification/AxiomAudit.lean"><img src="https://img.shields.io/badge/Axioms-Standard%20Only-lightgrey?style=flat-square" alt="Standard Axioms Only" /></a>
  <a href="propositionmap.pdf"><img src="https://img.shields.io/badge/Proposition%20Map-PDF-red?style=flat-square" alt="Proposition Map PDF" /></a>
</p>

<p>
  Official Lean 4 formalization of all <strong>31 numbered results (Appendices A to E)</strong> from<br />
  <em>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</em>.
</p>

</div>

## 🧩 Library Organization

The project contains 101 Lean source files split into four top-level directories:

- **[`EMA/`](EMA/)**: Main formalization of the paper's results and supporting lemmas, including the high-probability bounds of Theorem D.6.
- **[`External/`](External/)**: Formalization of cited external results. [`NguyenCung2026/`](External/NguyenCung2026/README.md) proves the real-valued specialization of Theorem 1 and Corollary 6 of Nguyen-Cung & Nguyen (2026), *Algorithmic Stability I: Concentration in Hilbert Space*, together with its supporting lemmas.
- **[`Shared/`](Shared/)**: Common subset-sum identities, conditional moment lemmas, and product-space Hoeffding tools imported by both `EMA/` and `External/`.
- **[`Verification/`](Verification/)**: Theorem registry (`TheoremRegistry.lean`), definition and statement checks (`StatementChecks.lean`), and axiom audits (`AxiomAudit.lean`, `ExternalAxiomAudit.lean`).

In particular, [`EMA.stabilityConcentration_holds`](External/NguyenCung2026/Corollary6.lean) discharges the intermediate `StabilityConcentration P N` hypothesis for the high-probability bounds of Theorem D.6 (`EMA.exposure_joint_bound` and `EMA.explicit_minibatch_rate` in [`EMA/Generalization/StabilityConcentration.lean`](EMA/Generalization/StabilityConcentration.lean)).

## 🛠️ Toolchain

| Component | Version | Pinned In |
| :--- | :--- | :--- |
| **Lean** | `leanprover/lean4:v4.36.0` | [`lean-toolchain`](lean-toolchain) |
| **Mathlib** | `v4.36.0` | [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) |

## 🚀 Building and Verifying

With Lean installed via [Elan](https://github.com/leanprover/elan), fetch the prebuilt Mathlib `.olean` caches and build:

```bash
lake exe cache get
lake build
```

Individual library targets:

```bash
lake build +Shared
lake build +External
lake build +EMA
lake build +Main
```

Axiom audits:

```bash
lake env lean Verification/ExternalAxiomAudit.lean
lake env lean Verification/AxiomAudit.lean
```

## 📂 Repository Structure

```text
EMA.lean                  # Paper library entry point
External.lean             # External literature entry point
Shared.lean               # Shared prerequisites entry point
Main.lean                 # Default build target (library + verification)

EMA/
  Foundations/
  Tracking/
  Geometry/
  Generalization/
  Auxiliary/

External/
  NguyenCung2026.lean
  NguyenCung2026/         # Nguyen-Cung & Nguyen (2026) formalization

Shared/
  ConditionalMoments.lean
  Hoeffding.lean
  SubsetSums.lean

Verification/
  TheoremRegistry.lean
  StatementChecks.lean
  AxiomAudit.lean
  ExternalAxiomAudit.lean

propositionmap.pdf
lean-toolchain
lakefile.toml
lake-manifest.json
README.md
```

## 📑 Proposition-to-Code Correspondence

[`propositionmap.pdf`](propositionmap.pdf) maps all 31 numbered results in Appendices A–E to their Lean declarations and summarizes the notation and modelling conventions used throughout the codebase.
