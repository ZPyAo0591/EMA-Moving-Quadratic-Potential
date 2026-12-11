# Lean 4 formalization — EMA as Gradient Descent on a Moving Quadratic Potential

Source: `overleaf-project/main.tex`, appendices A–E (`sections/appendix/appendix_{a..e}.tex`).
The main-text "Main Results" section is currently an empty stub and is not `\input` by
`main.tex`; every inventoried result lives in the appendices.

## Toolchain and version selection

| Component | Pin | Why |
|---|---|---|
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`) | The only toolchain installed under `~/.elan`; no system install was needed. |
| Mathlib | tag `v4.36.0` → commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`) | Mathlib's release tag that matches the installed Lean exactly. The prebuilt `.olean` cache was fetched with Mathlib's post-update hook (`lake exe cache get`, 9117 files). |

Transitive dependencies (batteries, aesop, Qq, proofwidgets, plausible, importGraph,
LeanSearchClient, Cli) are pinned in `lake-manifest.json`. Keep `lean-toolchain` and
`lake-manifest.json` under version control. Do not run `lake update` again unless you mean to change the pin.

## Build

```
cd research/lean
lake build +Main      # builds EMA + Verification/* ; prints #check and #print axioms output
lake build +EMA       # mathematical library only
lake env lean EMA/Tracking/Expansion.lean   # single-file check
```

`Main` is an import-only target with no `def main`. `lakefile.toml` declares two libraries:
`EMA` (`EMA.lean`, `EMA/**`) and `Main` (`Main.lean`, `Verification/**`), and both are default targets.
The warning "imports `Mathlib` … designed for use with the module system" is a harmless
advisory from the new module system and does not affect soundness.

## Layout

```
EMA.lean                         umbrella: imports all mathematical modules
Main.lean                        imports EMA + Verification modules
EMA/Foundations/Weights.lean     q_{T,t}, sum = 1, positivity, recursion
EMA/Foundations/Dynamics.lean    online w_t, EMA w̃_t, lag w̃_t - w_t, linearity
EMA/Foundations/Potential.lean   quadPot, φ_t(z;H), Q_T(z;H), c_T
EMA/Foundations/Optimizers.lean  momentum, Adam moments/weights/update, signSGD
EMA/Foundations/OptimizerBounds.lean  l2norm; SGD/Momentum/Adam/signSGD rows of prop:optimizer_updates
EMA/Foundations/Polar.lean       exact polar factor pol (= P Rᵀ for any compact SVD), Muon row
EMA/Foundations/OptimizerUpdates.lean prop:optimizer_updates (assembled)
EMA/Tracking/Expansion.lean      lem:ema_expansion (+ lag, restart, recursion, inverse identities)
EMA/Tracking/Variational.lean    prop:moving_quadratic_potential (+ proof identities, mutual inverse)
EMA/Tracking/WorstCase.lean      thm:worst_case (+ equality case, memory age/size, restart)
EMA/Tracking/Asymptotics.lean    half-life, limsup lag relations (ℝ≥0∞) + attainment, lag→0 iff α_tu_t→0, sharp domain example
EMA/Tracking/PotentialEvolution.lean  prop:potential_evolution (+ energy tracking/budget)
EMA/Geometry/Covariance.lean     outer products (rankOne), Σ_T, E_T, K_T
EMA/Geometry/HistoricalPotential.lean Q_T recursions, value form of eq:quadratic_identity
EMA/Geometry/HistoricalCovariance.lean lem:historical_covariance (Σ_T recursion/tracking, trace, argmin)
EMA/Geometry/DirectionalEnergy.lean  lem:directional_energy (SOS identity, spectral family)
EMA/Geometry/SpectralRoots.lean   existence/uniqueness of θ_T, θ'_T
EMA/Geometry/GeometryEnergy.lean  thm:geometry_energy (spectral/uniform bounds and optimality)
EMA/Geometry/Dispersion.lean      trace bounds, terminal bound, pairwise form, boundary cases
EMA/Geometry/Kernel.lean          K_T recursion, aᵀK_Ta triangular form, K_T ≻ 0, Σ_T = U K Uᵀ
EMA/Geometry/KernelFactors.lean   ∑K_T, tr K_T, worst-case/constant-step/domain trace bounds
EMA/Geometry/PredictiveMemory.lean thm:predictive_memory (global/local, sharpness, affine)
EMA/Geometry/GeometryWork.lean    eq:geometry_work, eq:dispersion_energy, range Σ_T, Σ_T → 0
EMA/Geometry/EigenvalueBounds.lean λ_k(E_T)/(1+√β)² ≤ λ_k(Σ_T) ≤ λ_k(E_T)/(1-√β)² (Courant–Fischer step)
EMA/Geometry/PredictionDiversity.lean eq:prediction_diversity_geometry, D√(c_T/2), affine diversity, restart (any T₀)
EMA/Geometry/HistoryInputs.lean   pathwise inputs of thm:explicit_history (kernel Minkowski, MA(1), c_T bounds)
EMA/Geometry/MatrixForm.lean      ℝ^{d×d} forms: Loewner ⇔ Matrix.PosSemidef, thm:geometry_energy (matrix form), Σ_T = U_T K_T U_Tᵀ, K_T PosDef
EMA/Geometry/MatrixPotential.lean lem:historical_covariance (matrix form: Matrix.trace, PosSemidef, ker H)
EMA/Geometry/PredictiveSharpness.lean coefficient-optimality form of both sharpness claims of thm:predictive_memory
EMA/Auxiliary/EigenvalueComparison.lean vᵀAv ≤ c vᵀBv ⇒ λ_k(A) ≤ c λ_k(B) (eigenvalue comparison)
EMA/Auxiliary/WeightedMoments.lean        lem:weighted_covariance (operator form)
EMA/Auxiliary/WeightedMomentsMatrix.lean  lem:weighted_covariance (ℝ^d matrix form)
EMA/Auxiliary/Quadratic.lean     quadratic-form algebra, gradient of ½(z-c)ᵀH(z-c)
EMA/Auxiliary/LinearRecursion.lean  unrolling x_{n+1} = c (x_n + d_n)
EMA/Auxiliary/Loewner.lean       Loewner order via quadratic forms, tr(H x xᵀ), PSD kernel fact
EMA/Auxiliary/Chebyshev.lean     s_t (Chebyshev U), sin formula, positivity, ratio monotonicity
EMA/Auxiliary/Taylor.lean        ‖f y - f x - J x (y-x)‖ ≤ M/2‖y-x‖² (Lipschitz Jacobian)
EMA/Generalization/Defs.lean     risks, p_T, h_k, ρ_T, χ_T, χ*_T
EMA/Generalization/RetainedResponse.lean  lem:retained_scalar_response (+ eq:scalar_response)
EMA/Generalization/TemporalKernel.lean    lem:temporal_correlation_kernel (closed form, limit)
EMA/Generalization/ResponseMass.lean      lem:response_mass (+ finite masses, comparison, upper bound)
EMA/Generalization/CorrelationKernel.lean ∑ q_s q_t r^abs(s-t) = χ_T, χ*_T decomposition and limit
EMA/Generalization/KernelRemarks.lean     separated diagonal of χ_T, middle line of eq:response_first_mass, double-series value of χ
EMA/Auxiliary/ConditionalMoments.lean     lem:conditional_second_moments (+ conditional centering, L² Cauchy–Schwarz/Minkowski)
EMA/Auxiliary/Martingale.lean             lem:martingale_moments (i) eq:martingale_isometry
EMA/Auxiliary/CoshInequalities.lean       cosh√v convexity, Pinelis chord bound, subgradient of cosh(λ‖x‖)
EMA/Auxiliary/MartingaleConcentration.lean lem:martingale_moments (ii) Hilbert-space Pinelis maximal bound; martingale_moments
EMA/Geometry/StochasticHistory.lean       thm:explicit_history (explicit_history, history_constant; L² kernel Minkowski)
EMA/Auxiliary/CondLaw.lean                regular conditional distribution given a σ-algebra (condDistrib g id μ), disintegration
EMA/Auxiliary/CondIndepProduct.lean       E[⟪X,Y⟫|𝓕] = ⟪E[X|𝓕],E[Y|𝓕]⟫ for conditionally independent X, Y
EMA/Auxiliary/Minibatch.lean              lem:minibatch_moments (any Ω via conditional laws; Mathlib iCondIndepFun version)
EMA/Auxiliary/UpdateSensitivity.lean      eq:update_sampling_variance (pair variance under the conditional law)
EMA/Auxiliary/BoundedDifferences.lean     lem:bounded_differences (McDiarmid via iterated Hoeffding; heterogeneous spaces)
EMA/Auxiliary/MeasurePreserving.lean      change of variables along measure-preserving maps
EMA/Auxiliary/GaussianModel.lean          Gaussian product space (witness space for sharpness claims only)
EMA/Generalization/CorrelationStability.lean  thm:correlation_stability (both bounds, equality case)
EMA/Generalization/CorrelationSharpness.lean  thm:correlation_stability (AR(1) sharpness witnesses)
EMA/Generalization/ExposureConcentration.lean thm:exposure_concentration (+ eq:exposure_second_moment)
EMA/Generalization/ReshuffleMemory.lean   lem:reshuffle_memory (+ eq:reshuffle_exposure, uniform permutations)
EMA/Generalization/ReplaceOne.lean        lem:replace_one (coordinate swap Z_i ↔ Z'_i preserves P^N ⊗ P^N)
EMA/Generalization/HighProbabilityMemory.lean thm:high_probability_memory (fixed seed; replace-one + McDiarmid)
EMA/Auxiliary/FirstOrderConvex.lean       StrongConvexOn + Lipschitz derivative ⇒ first-order sandwich
EMA/Generalization/HistoricalLearning.lean thm:historical_learning, pathwise clauses (eq:historical_learning, eq:predictive_benefit)
EMA/Generalization/HistoricalLearningExpected.lean thm:historical_learning, eq:explicit_predictive_benefit
EMA/Generalization/CorrelatedHistory.lean  eq:correlated_history_potential, endpoint identity, common-law transfer
EMA/Generalization/CorrelatedBenefit.lean  thm:correlated_predictive_benefit (general and stationary clauses)
EMA/Generalization/PerturbationMemory.lean eq:perturbation_potential, eq:perturbation_energy, representation-defect bound
EMA/Generalization/PotentialStability.lean thm:potential_stability (eq:potential_stability, eq:generalization_memory)
EMA/Generalization/SamplePropagation.lean  thm:sample_propagation, first-moment clause and eq:sample_rate
EMA/Generalization/TemporalStability.lean  thm:sample_propagation, second moment and eq:temporal_generalization_final
EMA/Generalization/TemporalSharpness.lean  thm:sample_propagation, sharpness witness (Gaussian innovations, natural filtration)
EMA/Tracking/Fluctuations.lean            prop:tracking_fluctuations (any probability space; a.s. form
                                          tracking_fluctuations_ae is the registered declaration)
EMA/Auxiliary/SubsetSums.lean             Boolean-lattice combinatorics (Möbius, binomial inversion, partial alternating sums)
EMA/Auxiliary/Hoeffding.lean              Hoeffding–Efron–Stein decomposition on P^N (integrate-out operators, interactions)
EMA/Generalization/DatasetMemory.lean     thm:dataset_memory (eq:dataset_memory, Ψ_{T,I}=∑D_J, inversion, truncations, order k)
EMA/Generalization/DatasetSharpness.lean  thm:dataset_memory optimality (sign example; constants 1, 1/N, 1/k)
EMA/Auxiliary/MetricProjection.lean       metric projection onto closed convex sets (nonexpansive)
EMA/Generalization/ProjectedSGD.lean      projected minibatch SGD, eq:minibatch_pair_recursion, retained exposure
EMA/Generalization/ExposureExpectation.lean thm:independent_exposure_bound (iii) |γ̃_T| ≤ 2AαG∑h_k/N
EMA/Generalization/SignedGapFirst.lean    thm:explicit_signed_gap first-moment bound (+ eq:history_point_radius, eq:history_radius_average)
EMA/Generalization/SignedGapHistory.lean  thm:explicit_signed_gap history bound; uniform-sampling seed model, natural filtration, update variance σ²/b₀
EMA/Generalization/SignedGapFinal.lean    thm:explicit_signed_gap eq:signed_gap_final; eq:paired_minibatch_second_moment
EMA/Generalization/ExposureHighProbability.lean thm:independent_exposure_bound (i), (ii) from step (a)
                                          (hypothesis StabilityConcentration = Cor. 6); eq:exposure_balance
EMA/Auxiliary/HoeffdingOps.lean           P_J E_M, P_J P_K, product Laplacian 𝓛 and 𝓛⁻¹, Dirichlet identities
EMA/Auxiliary/StabilityRiesz.lean         R_ij, Lemma 3 (L² contraction), K_ij / Lemma 7, reconstruction (4.12)
EMA/Auxiliary/VariationalDecomposition.lean Lemma 4 (f = ψ + 𝓛u; minimiser without weak compactness)
EMA/Auxiliary/StabilityWeakType.lean      T_Ω, P̂, Lemma 5 (weak type (1,1), constant 5)
EMA/Auxiliary/StabilityInterpolation.lean Lemma 6 (interpolation, constant A_q), eq. (4.8)
EMA/Auxiliary/StabilityMoment.lean        Theorem 1 of nguyencung2026algorithmic: E|∑h_i|^p ≤ (15p‖Ω‖_F)^p, p ≥ 3
EMA/Auxiliary/Bernstein.lean              two-sided Bernstein inequality for i.i.d. bounded coordinates
EMA/Generalization/StabilityConcentration.lean Corollary 6 (stabilityConcentration_holds, constant 84);
                                          thm:independent_exposure_bound (i), (ii) unconditional
Verification/TheoremRegistry.lean  #check of every mapped declaration
Verification/StatementChecks.lean  sanity examples for definitions/edge cases
Verification/AxiomAudit.lean       #print axioms for mapped declarations
reports/                         theorem map, dependencies, issues, verification report
```

## Modelling conventions (summary; details in `reports/theorem_mapping.md`)

* Vectors live in an arbitrary real vector space or real inner product space `E`. The paper
  uses `E = ℝ^d`, which is `EuclideanSpace ℝ (Fin d)` here. Statements proved for general `E`
  specialise to `ℝ^d`.
* `x xᵀ` is `InnerProductSpace.rankOne ℝ x x : E →L[ℝ] E`, which Mathlib proves equals
  `Matrix.vecMulVec x x` on `ℝ^d`. `⪯` is Mathlib's Loewner order on `E →L[ℝ] E`. On `ℝ^d`,
  `EMA.le_iff_posSemidef` shows it is the `Matrix.PosSemidef` order of the standard-basis matrices, and
  `geometry_energy_matrix` / `historical_covariance_matrix` state the appendix-C/E results literally for
  `d × d` matrices.
* Paper index `φ_{t-1}` (t ≥ 0) is `quadPot H (w t)`, which avoids the integer index `-1`.
* Hypotheses such as `β ∈ (0,1)` and `α_t > 0` are never built into definitions. Each theorem
  states exactly the hypotheses it uses.
* "Symmetric `H`" is `(H : E →ₗ[ℝ] E).IsSymmetric`. Gradients are Mathlib's `gradient`.
* Coordinatewise optimizers act on `ι → ℝ` with Euclidean norm `l2norm` (= the
  `EuclideanSpace ℝ ι` norm). Muon parameters are `p × q` matrices with coordinates
  `Fin p × Fin q` (`vecM`/`matV`). `∑ a²/b` uses `ℝ≥0∞` division (`0/0 = 0`, `a²/0 = ∞`).

* Stochastic layer (phase 4): `(Ω, m₀, μ)` is an arbitrary finite measure space unless stated otherwise.
  Sub-σ-algebras are explicit `m ≤ m₀`. Conditional expectations are Mathlib's `μ[f|m]`, and conditional
  identities hold `μ`-a.e. Conditional laws given a σ-algebra are `condLaw m g μ = condDistrib g id μ`.
  Mathlib's `CondIndepFun` is only used in statements that explicitly assume a standard Borel `Ω`.

* Appendix D, round 2: "conditional on a fixed seed" is a deterministic map `S ↦ w_t(S)` on `(𝒵^N, P^N)` =
  `dataLaw P N`. `intOut P K` integrates out the coordinates in `K` (= `∏_{i∈K}𝒫_i`). Projected SGD uses the metric
  projection `metricProj W`, and the seed fixes the initialization and the minibatch schedule.

* Appendix D, round 3: "independent uniform sampling with replacement" is `SchedUniform`. Each batch is
  independent of the initialization and the earlier batches, with i.i.d. uniform draws. `schedUniform_iid` shows
  that the `Measure.infinitePi` model satisfies it. The filtration is `schedFiltration`,
  `𝓕_t = σ(w₀, J_<t, S, Z')`.

* Almost-sure convention (appendix A: "stochastic assumptions and conditional relations hold almost surely"):
  since Phase 06 the update relation `u_t = A_t(s_t, g_t)` (`tracking_fluctuations_ae`, `explicit_history`,
  `history_constant`, `explicit_predictive_benefit`) and the comparison conditions for random histories (D.1, D.2)
  are hypotheses that hold `μ`-a.e.

Status of every source result: see `reports/theorem_mapping.md` and the registry
(Phase 06: 31 proved, 0 partial; step (a) of `thm:independent_exposure_bound`, Corollary 6 of
`nguyencung2026algorithmic`, is proved as `EMA.stabilityConcentration_holds`). Transcribed statement checks:
`Verification/StatementChecks.lean`, section `Phase06`.
