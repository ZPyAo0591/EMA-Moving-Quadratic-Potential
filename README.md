<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Lean 4 Formalization</strong></p>

<p>
  <img src="https://img.shields.io/badge/Lean%204-v4.36.0-blue?style=flat-square" alt="Lean 4 v4.36.0" />
  <img src="https://img.shields.io/badge/Mathlib-v4.36.0-informational?style=flat-square" alt="Mathlib v4.36.0" />
  <img src="https://img.shields.io/badge/Results-31%20%2F%2031%20Verified-brightgreen?style=flat-square" alt="31/31 Verified" />
  <img src="https://img.shields.io/badge/sorry-0-success?style=flat-square" alt="Zero Sorry" />
  <img src="https://img.shields.io/badge/Axioms-Standard%20Only-lightgrey?style=flat-square" alt="Standard Axioms Only" />
  <a href="proposition_map.pdf"><img src="https://img.shields.io/badge/Proposition%20Map-PDF-red?style=flat-square" alt="Proposition Map PDF" /></a>
</p>

<p>
  Official Lean 4 formalization of all <strong>31 numbered results (Appendices A to E)</strong> from<br />
  <em>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</em>.
</p>

<p>
  All results are formally proved without <code>sorry</code> or custom axioms<br />
  (using only Lean's standard <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>).
</p>

</div>

<h2>🧩 Library Separation</h2>

<p>
  To keep attribution clean, our paper's proofs and the independent formalization of an external cited corollary are organized into two separate Lake libraries:
</p>

<ul>
  <li>
    <strong><code>EMA/</code> (<code>lake build +EMA</code>)</strong>: Contains <strong>exclusively</strong> the results of our paper. In <code>EMA/Generalization/ExposureHighProbability.lean</code>, the high-probability clauses of Theorem D.6 take the cited stability concentration result (<code>EMA.StabilityConcentration P N</code>) as an explicit hypothesis.
  </li>
  <li>
    <strong><code>External/NguyenCung2026/</code> (<code>lake build +External</code>)</strong>: A standalone formalization of Corollary 6 (together with Lemmas 2 to 7 and Theorem 1) of Nguyen-Cung &amp; Nguyen (2026), which discharges <code>StabilityConcentration P N</code> unconditionally and instantiates Theorem D.6 in <code>Corollary6.lean</code>.
  </li>
</ul>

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
      <td><code>lean-toolchain</code></td>
    </tr>
    <tr>
      <td><strong>Mathlib</strong></td>
      <td><code>v4.36.0</code></td>
      <td><code>lake-manifest.json</code></td>
    </tr>
  </tbody>
</table>

<h2>🚀 Building and Verifying</h2>

<p>Fetch prebuilt Mathlib <code>.olean</code> caches and build:</p>

```bash
lake exe cache get
lake build
```

<p>Individual build targets:</p>

```bash
lake build +EMA       # Our paper's library only (no external corollary proofs)
lake build +External  # Standalone verification of Nguyen-Cung & Nguyen (2026), Corollary 6
lake build +Main      # Full library + theorem index, statement checks, and #print axioms audit
```

<h2>📂 Repository Structure</h2>

```text
EMA.lean                  Root module for our paper's library
Main.lean                 Verification entry point (EMA + External + Verification/*)
proposition_map.pdf       Complete paper-to-Lean proposition correspondence (typeset PDF)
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

<h2>📑 Proposition-to-Code Correspondence</h2>

<p>
  A complete one-to-one mapping between all 31 mathematical statements in Appendices A to E and their verbatim Lean 4 declarations (with clickable source line links) is provided in <a href="proposition_map.pdf"><code>proposition_map.pdf</code></a>.
</p>
