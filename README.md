<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Lean 4 Formalization</strong></p>

<p>
  <img src="https://img.shields.io/badge/Lean%204-v4.36.0-blue?style=flat-square" alt="Lean 4 v4.36.0" />
  <img src="https://img.shields.io/badge/Mathlib-v4.36.0-informational?style=flat-square" alt="Mathlib v4.36.0" />
  <a href="Verification/server-audit.json"><img src="https://img.shields.io/badge/Server%20Audit-31%20%2F%2031%20Verified-brightgreen?style=flat-square" alt="31/31 verified in server audit" /></a>
  <a href="Verification/server-audit.json"><img src="https://img.shields.io/badge/sorry-0-success?style=flat-square" alt="Zero sorry dependencies in server audit" /></a>
  <a href="Verification/server-audit.json"><img src="https://img.shields.io/badge/Axioms-Standard%20Only-lightgrey?style=flat-square" alt="Standard axioms only in server audit" /></a>
  <a href="propositionmap.pdf"><img src="https://img.shields.io/badge/Proposition%20Map-PDF-red?style=flat-square" alt="Proposition Map PDF" /></a>
</p>

<p>
  Official Lean 4 formalization of all <strong>31 numbered results (Appendices A to E)</strong> from<br />
  <em>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</em>.
</p>

<p>
  The final <a href="Verification/server-audit.json">server verification</a> recorded all 31 mapped results as proved and 223 audited declarations,<br />
  with no <code>sorry</code> dependencies or nonstandard axioms<br />
  (only Lean's standard <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>).
</p>

</div>

<h2>🧩 Library Organization</h2>

<p>
  The project separates the paper's mathematical results, cited external results, shared mathematical tools, and verification modules. Common definitions and lemmas are reused through imports rather than duplicated.
</p>

<ul>
  <li>
    <strong><a href="EMA/"><code>EMA/</code></a> (<code>lake build +EMA</code>)</strong>: Contains the paper's mathematical results and supporting lemmas, including the final high-probability bounds of Theorem D.6.
  </li>
  <li>
    <strong><a href="External/"><code>External/</code></a> (<code>lake build +External</code>)</strong>: Independently organized formalization of cited external literature. <a href="External/NguyenCung2026/README.md"><code>NguyenCung2026/</code></a> contains the real-valued specialization of Theorem 1 and Corollary 6 of Nguyen-Cung &amp; Nguyen (2026), <em>Algorithmic Stability I: Concentration in Hilbert Space</em>, and the supporting results needed here.
  </li>
  <li>
    <strong><a href="Shared/"><code>Shared/</code></a> (<code>lake build +Shared</code>)</strong>: Reusable subset-sum identities, conditional moments, and product-space Hoeffding tools shared by the mathematical libraries.
  </li>
  <li>
    <strong><a href="Verification/"><code>Verification/</code></a> (<code>lake build +Main</code>)</strong>: Contains the theorem registry, statement checks, kernel axiom audits, and the historical server audit record.
  </li>
</ul>

<p>
  <strong>Dependency structure.</strong> Arrows point from prerequisites to dependent libraries. The external library does not import paper modules from <code>EMA/</code>. Existing declaration names and namespaces are retained for compatibility with the proposition map and audit records.
</p>

```mermaid
graph TD
    M[Mathlib] --> S[Shared]
    S --> X[External]
    S --> E[EMA]
    X --> E
    E --> V[Verification / Main]
    X --> V
```

<p>
  The external theorem <a href="External/NguyenCung2026/Corollary6.lean"><code>EMA.stabilityConcentration_holds</code></a> discharges the intermediate <code>StabilityConcentration P N</code> hypothesis in the final high-probability bounds of Theorem D.6: <code>EMA.exposure_joint_bound</code> and <code>EMA.explicit_minibatch_rate</code>, both located in <a href="EMA/Generalization/StabilityConcentration.lean"><code>EMA/Generalization/StabilityConcentration.lean</code></a>. The external result is proved, not assumed as an additional axiom.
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

<p>With the Lean toolchain installed via Elan, fetch prebuilt Mathlib <code>.olean</code> caches and build:</p>

```bash
lake exe cache get
lake build
```

<p>Individual build targets:</p>

```bash
lake build +Shared    # Shared mathematical tools
lake build +External  # Independent external literature library
lake build +EMA       # Paper library and its dependencies
lake build +Main      # Full library and verification modules (default target)
```

<p>Explicit verification commands:</p>

```bash
lake env lean Verification/StatementChecks.lean
lake env lean Verification/AxiomAudit.lean
```

<p>Independent external verification:</p>

```bash
lake build +External
lake env lean Verification/ExternalAxiomAudit.lean
```

<h2>📂 Repository Structure</h2>

```text
EMA.lean                  Root module for the paper library
External.lean             Root module for external literature
Shared.lean               Root module for shared mathematical tools
Main.lean                 Full verification entry point
propositionmap.pdf        Paper-to-Lean proposition correspondence
EMA/
  Foundations/            EMA weights, dynamics, quadratic potentials, optimizer characterizations
  Tracking/               Expansion, variational characterization, bounds, potential evolution,
                          and conditional update fluctuations
  Geometry/               Historical covariance, update energy, kernels, spectral bounds,
                          stochastic history, and predictive memory
  Generalization/         Historical learning, sample perturbations, dataset variance,
                          retained exposure, and generalization bounds
  Auxiliary/              Supporting mathematical lemmas for the paper
External/
  NguyenCung2026.lean     External literature entry point
  NguyenCung2026/         Theorem 1, Corollary 6, and supporting concentration results
    README.md             Reference, formalization scope, and module index
Shared/
  ConditionalMoments.lean
  Hoeffding.lean
  SubsetSums.lean
Verification/
  TheoremRegistry.lean    Declaration checks (#check)
  StatementChecks.lean    Definition, boundary, and transcribed statement checks
  AxiomAudit.lean         Full kernel axiom audit (223 distinct declarations)
  ExternalAxiomAudit.lean Independent audit of external results
  server-audit.json       Historical server verification record
```

<h2>✅ Verification Record</h2>

<table>
  <thead>
    <tr><th align="left">Item</th><th align="left">Result</th></tr>
  </thead>
  <tbody>
    <tr><td>Numbered paper results (server record)</td><td>31 / 31 proved</td></tr>
    <tr><td>Audited declarations (server record)</td><td>223</td></tr>
    <tr><td>Missing axiom outputs / unexpected axioms / open labels</td><td>0 / 0 / 0 (server record)</td></tr>
    <tr><td>Current full audit list</td><td>223 distinct declarations</td></tr>
    <tr><td>Current Lean source files</td><td>101</td></tr>
  </tbody>
</table>

<p>
  The original <a href="Verification/server-audit.json">server audit record</a> (2026-12-11) predates the directory reorganization. The current full audit list matches its 223 distinct declarations. A fresh build is required to verify the reorganized layout; the historical record is not a new compilation certificate.
</p>

<h2>📑 Proposition-to-Code Correspondence</h2>

<p>
  The correspondence between all 31 numbered mathematical results in Appendices A to E and their Lean 4 declarations is provided in <a href="propositionmap.pdf"><code>propositionmap.pdf</code></a>.
</p>

<p>
  Lean checks the formal statements and their proofs. The correspondence with the manuscript has been reviewed separately; semantic equivalence with the manuscript is not itself certified by the Lean kernel. The proposition map describes the modelling conventions and scope of the formalization.
</p>
