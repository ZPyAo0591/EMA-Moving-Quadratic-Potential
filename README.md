<div align="center">

<h1>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</h1>

<p><strong>Lean 4 Formalization</strong></p>

<p>
  <img src="https://img.shields.io/badge/Lean%204-v4.36.0-blue?style=flat-square" alt="Lean 4 v4.36.0" />
  <img src="https://img.shields.io/badge/Mathlib-v4.36.0-informational?style=flat-square" alt="Mathlib v4.36.0" />
  <img src="https://img.shields.io/badge/Results-31%20%2F%2031%20Verified-brightgreen?style=flat-square" alt="31/31 Verified" />
  <img src="https://img.shields.io/badge/sorry-0-success?style=flat-square" alt="Zero Sorry" />
  <img src="https://img.shields.io/badge/Axioms-Standard%20Only-lightgrey?style=flat-square" alt="Standard Axioms Only" />
  <a href="propositionmap.pdf"><img src="https://img.shields.io/badge/Proposition%20Map-PDF-red?style=flat-square" alt="Proposition Map PDF" /></a>
</p>

<p>
  Official Lean 4 formalization of all <strong>31 numbered results (Appendices A to E)</strong> from<br />
  <em>Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials</em>.
</p>

<p>
  All 31 mapped results are formally proved. The final verification recorded 223 audited declarations,<br />
  with no <code>sorry</code> dependencies or nonstandard axioms<br />
  (only Lean's standard <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>).
</p>

</div>

<h2>🧩 Library Organization</h2>

<p>
  The mathematical library contains the results of our paper and the supporting formalization of the external stability concentration result cited in Theorem D.6. The verification modules are organized separately:
</p>

<ul>
  <li>
    <strong><code>EMA/</code> (<code>lake build +EMA</code>)</strong>: Contains the mathematical results and supporting lemmas. The cited Corollary 6 of Nguyen-Cung &amp; Nguyen (2026) and its supporting results are formalized in <code>EMA/Generalization/StabilityConcentration.lean</code> and the relevant <code>EMA/Auxiliary/</code> modules. The theorem <code>EMA.stabilityConcentration_holds</code> discharges the intermediate <code>StabilityConcentration P N</code> hypothesis in the final high-probability bounds of Theorem D.6, namely <code>EMA.exposure_joint_bound</code> and <code>EMA.explicit_minibatch_rate</code>.
  </li>
  <li>
    <strong><code>Verification/</code> (<code>lake build +Main</code>)</strong>: Contains the theorem registry, statement checks and kernel axiom audit.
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
lake build +EMA       # Mathematical library, including supporting results
lake build +Main      # Full library + theorem index, statement checks, and #print axioms audit
```

<h2>📂 Repository Structure</h2>

```text
EMA.lean                  Root module for the mathematical library
Main.lean                 Verification entry point (EMA + Verification/*)
propositionmap.pdf       Complete paper-to-Lean proposition correspondence (typeset PDF)
EMA/
  Foundations/            Weights q_{T,t}, online/EMA dynamics, quadratic potentials,
                          and optimizer characterizations (SGD, Momentum, Adam, signSGD, Muon)
  Tracking/               EMA expansion, variational characterization, worst-case bounds,
                          potential evolution, and conditional update fluctuations
  Geometry/               Historical covariance Σ_T, update energy E_T, kernel K_T,
                          sharp spectral dispersion bounds, stochastic history, predictive memory
  Generalization/         Historical learning comparison, correlated history, potential stability,
                          sample propagation, dataset variance & Möbius inversion,
                          retained exposure bounds, stability concentration, and signed generalization transfer
  Auxiliary/              Weighted moments, conditional moments, martingales & Pinelis tail bound,
                          minibatch variance, McDiarmid bounded differences, Hoeffding tools,
                          and supporting stability concentration lemmas
Verification/
  TheoremRegistry.lean    Elaboration checks (#check) for all main and supporting declarations
  StatementChecks.lean    Definition, boundary and transcribed statement checks
  AxiomAudit.lean         Kernel axiom audit (#print axioms) across the registered and explicitly audited declarations
```

<h2>📑 Proposition-to-Code Correspondence</h2>

<p>
  The correspondence between all 31 numbered mathematical results in Appendices A to E and their Lean 4 declarations is provided in <a href="propositionmap.pdf"><code>propositionmap.pdf</code></a>.
</p>

<p>
  Lean checks the formal statements and their proofs. The correspondence with the manuscript has been reviewed separately; semantic equivalence with the manuscript is not itself certified by the Lean kernel. The proposition map describes the modelling conventions and scope of the formalization.
</p>
