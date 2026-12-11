<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Lean 4 Formalization</strong></p>

<p>
  <img src="https://img.shields.io/badge/Lean%204-v4.36.0-blue?style=flat-square" alt="Lean 4 v4.36.0" />
  <img src="https://img.shields.io/badge/Mathlib-v4.36.0-informational?style=flat-square" alt="Mathlib v4.36.0" />
  <a href="Verification/server-audit.json"><img src="https://img.shields.io/badge/Results-31%20%2F%2031%20Verified-brightgreen?style=flat-square" alt="31/31 Verified" /></a>
  <a href="Verification/server-audit.json"><img src="https://img.shields.io/badge/sorry-0-success?style=flat-square" alt="Zero Sorry Dependencies" /></a>
  <a href="Verification/server-audit.json"><img src="https://img.shields.io/badge/Axioms-Standard%20Only-lightgrey?style=flat-square" alt="Standard Axioms Only" /></a>
  <a href="propositionmap.pdf"><img src="https://img.shields.io/badge/Proposition%20Map-PDF-red?style=flat-square" alt="Proposition Map PDF" /></a>
</p>

<p>
  Official Lean 4 formalization of all <strong>31 numbered results (Appendices A to E)</strong> from<br />
  <em>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</em>.
</p>

<p>
  The <a href="Verification/server-audit.json">server verification</a> (2026-12-11) recorded all 31 mapped results as formally proved.<br />
  The reorganized project subsequently passed the kernel axiom audit of all 223 declarations,<br />
  including five independently audited external declarations, with no <code>sorry</code> dependencies<br />
  or nonstandard axioms (only <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>).
</p>

</div>

<h2>🧩 Library Organization</h2>

<p>
  The project contains 101 Lean source files, organized into mathematical libraries and verification modules. Common definitions and lemmas are reused through imports rather than duplicated.
</p>

<ul>
  <li>
    <strong><a href="EMA/"><code>EMA/</code></a></strong>: Contains the paper's mathematical results and supporting lemmas, including the final high-probability bounds of Theorem D.6.
  </li>
  <li>
    <strong><a href="External/"><code>External/</code></a></strong>: Independently organized formalization of cited external literature. <a href="External/NguyenCung2026/README.md"><code>NguyenCung2026/</code></a> contains the real-valued specialization of Theorem 1 and Corollary 6 of Nguyen-Cung &amp; Nguyen (2026), <em>Algorithmic Stability I: Concentration in Hilbert Space</em>, together with the supporting results.
  </li>
  <li>
    <strong><a href="Shared/"><code>Shared/</code></a></strong>: Reusable subset-sum identities, conditional moments, and product-space Hoeffding tools shared by the mathematical libraries.
  </li>
  <li>
    <strong><a href="Verification/"><code>Verification/</code></a></strong>: Contains the theorem registry, statement checks, kernel axiom audits, and the original server verification record.
  </li>
</ul>

<!-- <p>
  Arrows point from prerequisites to dependents. <code>External/</code> is independent of <code>EMA/</code>, while existing declaration names and namespaces are retained.
</p>

```mermaid
graph TD
    M[Mathlib] --> S[Shared]
    S --> X[External]
    S --> E[EMA]
    X --> E
    E --> V[Verification / Main]
    X --> V
``` -->

<p>
  The external theorem <a href="External/NguyenCung2026/Corollary6.lean"><code>EMA.stabilityConcentration_holds</code></a> discharges the intermediate <code>StabilityConcentration P N</code> hypothesis in the final high-probability bounds of Theorem D.6: <code>EMA.exposure_joint_bound</code> and <code>EMA.explicit_minibatch_rate</code>, both located in <a href="EMA/Generalization/StabilityConcentration.lean"><code>EMA/Generalization/StabilityConcentration.lean</code></a>. The external result is formally proved rather than assumed as an additional axiom.
</p>

<h2>🛠️ Toolchain</h2>

<table>
  <thead>
    <tr>
      <th align="left">Component</th>
      <th align="left">Version</th>
      <th align="left">Pinned In</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td><strong>Lean</strong></td>
      <td><code>leanprover/lean4:v4.36.0</code></td>
      <td><a href="lean-toolchain"><code>lean-toolchain</code></a></td>
    </tr>
    <tr>
      <td><strong>Mathlib</strong></td>
      <td><code>v4.36.0</code></td>
      <td><a href="lakefile.toml"><code>lakefile.toml</code></a>, <a href="lake-manifest.json"><code>lake-manifest.json</code></a></td>
    </tr>
  </tbody>
</table>

<h2>🚀 Building and Verifying</h2>

<p>With the Lean toolchain installed via Elan, fetch the prebuilt Mathlib <code>.olean</code> caches and build:</p>

```bash
lake exe cache get
lake build
```

<p>Individual library targets:</p>

```bash
lake build +Shared
lake build +External
lake build +EMA
lake build +Main
```

<p>Independent external and full-project kernel axiom audits:</p>

```bash
lake env lean Verification/ExternalAxiomAudit.lean
lake env lean Verification/AxiomAudit.lean
```

<h2>📂 Repository Structure</h2>

```text
EMA.lean                  # Paper library entry point
External.lean             # External library entry point
Shared.lean               # Shared mathematical library entry point
Main.lean                 # Default verification entry point

EMA/
  Foundations/
  Tracking/
  Geometry/
  Generalization/
  Auxiliary/

External/
  NguyenCung2026.lean
  NguyenCung2026/          # External proofs and reference README

Shared/
  ConditionalMoments.lean
  Hoeffding.lean
  SubsetSums.lean

Verification/
  TheoremRegistry.lean
  StatementChecks.lean
  AxiomAudit.lean
  ExternalAxiomAudit.lean
  server-audit.json

propositionmap.pdf
lean-toolchain
lakefile.toml
lake-manifest.json
README.md
```

<h2>📑 Proposition-to-Code Correspondence</h2>

<p>
  <a href="propositionmap.pdf"><code>propositionmap.pdf</code></a> maps all 31 numbered results to their Lean declarations and documents the modelling conventions and scope of the formalization.
</p>

<p>
  Lean verifies formal statements and proofs; their correspondence with the manuscript is reviewed separately, not certified by the kernel.
</p>
