/-
Sanity checks on core definitions, edge cases, and main theorem signatures
for the general time-varying deterministic schedule `β : ℕ → ℝ`.
-/
import EMA

namespace EMA.StatementChecks

open Finset

/-! ### Weights, EMA dynamics, and basic edge cases -/

-- `q_{0,0} = 1`, `q_{2,0} = β_0 β_1`, `q_{2,1} = (1 - β_0) β_1`, `q_{2,2} = 1 - β_1`.
example (β : ℕ → ℝ) : weight β 0 0 = 1 := by simp [weight, retProd]
example (β : ℕ → ℝ) : weight β 2 0 = β 0 * β 1 := by
  rw [weight_zero_right, retProd_succ_right β (by omega : 0 ≤ 1), retProd_step]
example (β : ℕ → ℝ) : weight β 2 1 = (1 - β 0) * β 1 := by
  rw [weight_of_pos (by decide : 1 ≠ 0), retProd_step]
example (β : ℕ → ℝ) : weight β 2 2 = 1 - β 1 := by
  rw [weight_of_pos (by decide : 2 ≠ 0), retProd_self, mul_one]
example (β : ℕ → ℝ) (T : ℕ) : ∑ t ∈ range (T + 1), weight β T t = 1 :=
  weight_sum β T

-- `w_1 = w_0 - α_0 u_0`, `w̃_0 = w_0`, `w̃_1 = β_0 w_0 + (1 - β_0) w_1`.
example (w₀ : ℝ) (α : ℕ → ℝ) (u : ℕ → ℝ) : online w₀ α u 1 = w₀ - α 0 * u 0 := by
  simp [online_succ]
example (β : ℕ → ℝ) (w : ℕ → ℝ) : ema β w 0 = w 0 := rfl
example (β : ℕ → ℝ) (w : ℕ → ℝ) : ema β w 1 = β 0 * w 0 + (1 - β 0) * w 1 := by
  simp [ema_succ]

-- Edge case `β_t ≡ 0`: the EMA is the online iterate itself.
example (w : ℕ → ℝ) (t : ℕ) : ema (fun _ => 0) w t = w t := by
  cases t <;> simp [ema_succ]

-- Edge case `β_t ≡ 1`: the EMA freezes at `w_0`.
example (w : ℕ → ℝ) (t : ℕ) : ema (fun _ => 1) w t = w 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ema_succ, ih]

-- `T = 0` in `eq:lag_expansion`: the lag vanishes (empty sum).
example (β : ℕ → ℝ) (w₀ : ℝ) (α : ℕ → ℝ) (u : ℕ → ℝ) : lag β (online w₀ α u) 0 = 0 := by
  simp [lag]

-- The quadratic potential with `H = I` is `½‖z - c‖²`.
example (c z : EuclideanSpace ℝ (Fin 3)) :
    quadPot (ContinuousLinearMap.id ℝ _) c z = (1 / 2) * ‖z - c‖ ^ 2 := quadPot_id c z

/-! ### Optimizer conventions -/

-- `0^0 = 1`: with `β = 0`, `a_{t,t} = 1` and `a_{t,s} = 0` for `s < t`.
example (t : ℕ) : momentWeight 0 t t = 1 := by simp [momentWeight]
example : momentWeight 0 1 0 = 0 := by simp [momentWeight]

-- Bias correction at `t = 0`: `m̂_0 = g_0` for `β₁ < 1`.
example (β₁ : ℝ) (hβ : β₁ ≠ 1) (g : ℕ → ℝ) : mhat β₁ g 0 = g 0 := by
  have : (1 - β₁) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  simp [mhat, momentum]
  field_simp

-- `a²/0 = +∞`: with `β₂ = 0` and `β₁ = 1/2` at `t = 1`, `∑ a²/b = +∞`.
example : adamRatioSum (1 / 2) 0 1 = ⊤ := by
  simp [adamRatioSum, momentWeight, Finset.sum_range_succ]
  exact ENNReal.div_zero (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num)

-- `0/0 = 0`: with `β₁ = β₂ = 0`, `∑ a²/b = 1` (only the `s = t` term survives).
example : adamRatioSum 0 0 1 = 1 := by
  simp [adamRatioSum, momentWeight, Finset.sum_range_succ]

-- `eq:optimizer_uniform_bound` with `∑ a²/b = +∞` (`β₁ = 1/2`, `β₂ = 0`, `t = 1`): the inner
-- `min{G/ε, √(d·∞)}` is `G/ε`, so the envelope is `max{G, √d, G/ε}`.
example (G ε : ℝ) (d : ℕ) :
    optimizerEnvelope (1 / 2) 0 G ε d 1 = max (max G √(d : ℝ)) (G / ε) := by
  have h : adamRatioSum (1 / 2) 0 1 = ⊤ := by
    simp [adamRatioSum, momentWeight, Finset.sum_range_succ]
    exact ENNReal.div_zero (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num)
  simp only [optimizerEnvelope, adamNormConst, h, ↓reduceIte]

-- `sign 0 = 0` and `pol 0 = 0`.
example : signUpdate (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
  funext j; simp [signUpdate]
example : pol (0 : Matrix (Fin 2) (Fin 3) ℝ) = 0 := pol_zero

/-! ### Historical geometry, normalized kernel, and predictive memory -/

-- `T = 0`: `Σ_0 = 0` and `E_0 = 0` (empty sum), so every Loewner bound is trivial there.
example (β : ℕ → ℝ) (w : ℕ → ℝ) : histCov β w 0 = 0 := histCov_zero β w
example (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → ℝ) : updateEnergy β α u 0 = 0 := by
  simp [updateEnergy]

-- `T = 1`: `Σ_1 = E_1` exactly.
example {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 3)) :
    histCov β (online w₀ α u) 1 = updateEnergy β α u 1 := geometry_T_one hβ w₀ α u

-- Normalized kernel Gram factorization: `M_T = L_Tᵀ L_T`.
example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (T : ℕ) :
    normKernelMat β T = Matrix.transpose (lowerFactorMat β T) * lowerFactorMat β T :=
  normKernelMat_gram hβ0 hβ1 T

-- Dimension instance: the theorem applies to `ℝ^1 = ℝ` and to `ℝ^d`.
example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {T : ℕ} (hT : 1 ≤ T) :=
  geometry_energy (E := ℝ) hβ0 hβ1 hT
example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w : ℕ → EuclideanSpace ℝ (Fin 4)) (T : ℕ) :=
  historical_covariance hβ0 hβ1 w T

-- Matrix form applies to `ℝ^3` (`d = 3 ≥ 1`).
example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {T : ℕ} (hT : 1 ≤ T) :=
  geometry_energy_matrix (d := 3) (by norm_num) hβ0 hβ1 hT

-- `T = 1`, matrix form: `Σ_1 = E_1` as `3 × 3` matrices.
example {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 3)) :
    histCovMat β (online w₀ α u) 1 = updateEnergyMat β α u 1 := by
  rw [histCovMat_eq, updateEnergyMat_eq, geometry_T_one hβ w₀ α u]

-- `T = 0`, matrix form: `Σ_0 = 0` and `U_0 K_0 U_0ᵀ = 0`.
example (β : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) : histCovMat β w 0 = 0 := by
  rw [histCovMat_eq, histCov_zero]; simp [opMat]
example (α : ℕ → ℝ) (β : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2)) :
    updMat α u 0 * kernelMat β 0 * (updMat α u 0).transpose = 0 := by
  ext a b; simp [Matrix.mul_apply]

-- `K_1` is positive definite for `0 < β_t < 1`.
example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) : (kernelMat β 1).PosDef :=
  kernelMat_posDef hβ0 hβ1 1

-- Eigenvalue corollary in `ℝ^3`.
example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (w₀ : EuclideanSpace ℝ (Fin 3))
    (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 3)) {T : ℕ} (hT : 1 ≤ T) (k : Fin 3) :=
  geometry_eigenvalue_bounds hβ0 hβ1 w₀ α u hT (finrank_euclideanSpace_fin) k

-- Prediction average and diversity at `T = 0`.
example (β : ℕ → ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) : predAvg β f w 0 = f (w 0) := predAvg_zero β f w
example (β : ℕ → ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) : predAvg β f w 0 - f (ema β w 0) = 0 := by
  simp [ema]
example (β : ℕ → ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) : predDiv β f w 0 = 0 := by
  simp [predDiv]

-- Non-vacuity of `histMin`: `w_t = t` in `ℝ` with `β_t ≡ 1/2`, `T = 1` has `c_1 = 1/8 > 0`.
example : histMin (fun _ => (1 / 2 : ℝ)) (fun t : ℕ => (t : ℝ)) 1 = 1 / 8 := by
  rw [histMin_eq]
  simp [Finset.sum_range_succ, weight, retProd, ema_succ]
  norm_num

/-! ### Deterministic Appendix E kernels -/

-- `χ_0 = 0`, `ρ_T(1) = 1`, `ρ_0(r) = 1`.
example (β : ℕ → ℝ) (r : ℝ) : chiT β r 0 = 0 := by simp [chiT]
example (β : ℕ → ℝ) (T : ℕ) : rhoT β 1 T = 1 := by simp [rhoT, weight_sum]
example (β : ℕ → ℝ) (r : ℝ) : rhoT β r 0 = 1 := by simp [rhoT, weight, retProd]

-- Finite-horizon response mass identity and upper bound.
example (β : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ^ 2 =
      (chiT β r T - (rhoT β r T - weight β T 0) ^ 2) / (1 - r ^ 2) :=
  response_mass_finite β hr0 hr1 T

example (β : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ^ 2 ≤ weightSqMass β T / (1 - r) ^ 2 :=
  response_mass_weight_sq β hr0 hr1 T

-- `eq:scalar_response` with `t = 1`: `z_1 ≤ k_0` (empty product).
example (z k r : ℕ → ℝ) (hr : ∀ t, 0 ≤ r t) (hz0 : z 0 = 0)
    (hrec : ∀ t, z (t + 1) ≤ r t * z t + k t) : z 1 ≤ k 0 := by
  have h := scalar_response z k r hr hz0 hrec 1
  rwa [Finset.sum_range_one, show Finset.Ioo 0 1 = (∅ : Finset ℕ) by decide,
    Finset.prod_empty, mul_one] at h

/-! ### Stochastic layer and signed generalization gap checks -/

-- Uniform law on permutations is a probability measure (lem:reshuffle_memory).
example : MeasureTheory.IsProbabilityMeasure (unifPerm 3) := inferInstance
-- Equal within-epoch weights give zero epoch variance.
example (c : ℝ) : epochVar (n := 1) (N := 2) (fun _ _ => c) = 0 := by
  simp [epochVar, Fin.sum_univ_two]; ring
-- Replace-one swap exchanges `Z_i` and `Z'_i` and leaves other coordinates fixed.
example (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (swapCoord 0 x).1 0 = x.2 0 ∧ (swapCoord 0 x).2 0 = x.1 0 ∧ (swapCoord 0 x).1 1 = x.1 1 := by
  simp [swapCoord]
-- Empirical risk with one sample is the sample loss.
example (ℓ : ℝ → ℝ → ℝ) (Z : Fin 1 → ℝ) (w : ℝ) : empRisk ℓ Z w = ℓ w (Z 0) := by
  simp [empRisk]

-- Non-vacuity of `SchedUniform` (independent uniform sampling with replacement).
example : SchedUniform (MeasureTheory.Measure.infinitePi fun _ : ℕ => unifPi 2 3)
    (fun _ : ℕ → Fin 2 → Fin 3 => (0 : ℝ)) (fun θ t => θ t) :=
  schedUniform_iid 0
example : ∫ J, drawCount J (0 : Fin 3) ∂unifPi 2 3 = 2 * (3 : ℝ)⁻¹ := integral_drawCount 0
example : ∫ J, drawCount J (0 : Fin 3) ^ 2 ∂unifPi 2 3
    = (2 * (3 : ℝ)⁻¹) ^ 2 + 2 * (3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹) := integral_drawCount_sq 0

-- `batchOrder` and `pDelta` checks (Theorem D.7).
example (sched : ℕ → Fin 3 → Fin 5) : batchOrder (T := 2) sched 4 = sched 1 1 := rfl
example (sched : ℕ → Fin 3 → Fin 5) : batchOrder (T := 2) sched 2 = sched 0 2 := rfl
example {δ : ℝ} (hδ : 0 < δ) : pDelta δ = 2 + Real.log (1 / δ) := by
  unfold pDelta
  rw [div_eq_mul_one_div, Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp]

-- `StabilityConcentration` holds for every probability measure and every `N ≥ 1`.
example : StabilityConcentration (MeasureTheory.Measure.dirac (0 : ℝ)) 3 :=
  stabilityConcentration_holds _
example : ¬ StabilityConcentration (MeasureTheory.Measure.dirac (0 : ℝ)) 0 := by
  intro h
  have := h (fun _ _ => 1) 1 (fun _ => 0) (1 / 2) measurable_const (fun _ _ => by norm_num)
    (fun i => i.elim0) (by norm_num) (by norm_num)
  simp at this
  norm_num at this
example : (15 * (3 : ℝ) / 2 + 9 * 3 / (3 - 2)) ^ ((3 : ℝ) - 1) ≤ (15 * 3 / 2) ^ (3 : ℝ) :=
  moment_constant_le le_rfl

/-! ### Main theorem signature checks -/

section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

-- lem:ema_expansion (Appendix A), in `ℝ^d`, every `T ≥ 0`.
example {d : ℕ} {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (∀ t ≤ T, 0 < weight β T t) ∧ ∑ t ∈ range (T + 1), weight β T t = 1 ∧
    ema β (online w₀ α u) T = ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t ∧
    ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t
      = w₀ - ∑ t ∈ range T, (α t * (1 - retProd β t T)) • u t :=
  ema_expansion hβ0 hβ1 w₀ α u T

-- thm:worst_case (Appendix B): bound and attainment for general `β : ℕ → ℝ`.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {β : ℕ → ℝ}
    (hβ : ∀ t, 0 ≤ β t) {G : ℝ} (hG : 0 ≤ G) (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (T : ℕ) :
    (∀ u : ℕ → E, (∀ t < T, ‖u t‖ ≤ G) →
      ‖lag β (online w₀ α u) T‖ ≤ G * ∑ t ∈ range T, α t * retProd β t T) ∧
    (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
      ‖lag β (online w₀ α u) T‖ = G * ∑ t ∈ range T, α t * retProd β t T) :=
  worst_case hβ hG w₀ hα T

-- Theorem C.2, tracking fluctuation bound, a.s. form: `u_t = A_t(s_t, g_t)` a.s.
example {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℕ → ℝ) (u g : ℕ → Ω → E)
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) (G : ℝ)
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ)
    (σ : ℕ → ℝ) (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    (S : ℕ → Type*) [∀ t, MeasurableSpace (S t)] (s : ∀ t, Ω → S t)
    (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E) (hA : ∀ t, Measurable (A t))
    (hupd : ∀ t, ∀ᵐ ω ∂μ, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ) (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support, ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖)
    (T : ℕ) :
    ∫ ω, ‖∑ t ∈ range T, (α t * retProd β t T) • (u t ω - μ[u t | ℱ t] ω)‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) :=
  tracking_fluctuations_ae ℱ α β hadapt hu hG hg hgL σ hvar s hs A hA hupd κ hκ hsens T

-- lem:minibatch_moments (Appendix E).
example {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (hm : m ≤ m₀) {b : ℕ}
    (hb : 1 ≤ b) (gs : Fin b → Ω → E) (hmeas : ∀ i, Measurable (gs i))
    (hL2 : ∀ i, MemLp (gs i) 2 μ)
    (hind : ∀ i j, i ≠ j → ∀ᵐ ω ∂μ, condLaw m (fun ω => (gs i ω, gs j ω)) μ ω
      = (condLaw m (gs i) μ ω).prod (condLaw m (gs j) μ ω))
    (grad : Ω → E) (hgrad : StronglyMeasurable[m] grad) (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    μ[fun ω => (b : ℝ)⁻¹ • ∑ i, gs i ω - grad ω | m] =ᵐ[μ] 0 ∧
    ∀ σ : ℝ, (∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2) →
      μ[fun ω => ‖(b : ℝ)⁻¹ • ∑ i, gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2 / b :=
  minibatch_moments_condLaw hm hb hmeas hL2 hind hgrad hmean

-- lem:martingale_moments (Appendix E), eq:martingale_isometry.
example {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (ℱ : Filtration ℕ m₀)
    (n : ℕ → Ω → E) (T : ℕ) (hadapt : ∀ j ≤ T, StronglyMeasurable[ℱ j] (n j))
    (hmart : ∀ i j, i ≤ j → j ≤ T → μ[n j | ℱ i] =ᵐ[μ] n i) (h0 : n 0 =ᵐ[μ] 0)
    (hT : MemLp (n T) 2 μ) :
    ∫ ω, ‖n T ω‖ ^ 2 ∂μ = ∑ j ∈ range T, ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ :=
  martingale_isometry ℱ hadapt hmart h0 hT

-- lem:replace_one (Appendix E).
example {Θ 𝒵 W : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N : ℕ} [NeZero N]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (a : Θ → (Fin N → 𝒵) → W) (ℓ : W → 𝒵 → ℝ)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (a p.1.1 p.1.2) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (a p.1 p.2) (p.2 i))
      (Q.prod (Measure.pi fun _ : Fin N => P))) :
    ∫ ω, ((∫ z, ℓ (a ω.1 ω.2.1) z ∂P) - (N : ℝ)⁻¹ * ∑ i, ℓ (a ω.1 ω.2.1) (ω.2.1 i))
        ∂(Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P)))
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, (ℓ (a ω.1 (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i)
          - ℓ (a ω.1 ω.2.1) (ω.2.1 i))
        ∂(Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P))) :=
  replace_one Q P a ℓ hF hFi

-- Theorem D.7, eq:exposure_joint_bound.
example {𝒵 Θ E : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [MeasurableSpace E] {N n : ℕ} [NeZero N]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (out : Θ → (Fin N → 𝒵) → E) (hout : Measurable (Function.uncurry out))
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable (Function.uncurry ℓ)) (K : Set E)
    (hK : ∀ θ S, out θ S ∈ K) (A B : ℝ) (hA : 0 ≤ A)
    (hℓB : ∀ z, ∀ w ∈ K, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ v ∈ K, |ℓ w z - ℓ v z| ≤ A * ‖w - v‖)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) (J : Θ → Fin n → Fin N) (hJm : Measurable J)
    (hJ : Q.map J = Measure.pi fun _ : Fin n => Measure.uniformOfFinset (Finset.univ : Finset (Fin N)))
    (hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ ∑ s, a s * if J θ s = i then 1 else 0)
    (δ η : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |(∫ z, ℓ (out p.1 p.2) z ∂P) - (N : ℝ)⁻¹ * ∑ i, ℓ (out p.1 p.2) (p.2 i)|
        ≤ 84 * A * Real.log (Real.exp 2 / δ)
            * √((∑ s, a s) ^ 2 / N ^ 2
              + (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) ^ 2 / N * ∑ s, a s ^ 2)
          + B * √(Real.log (Real.exp 2 / δ) / N) + 2 * B * Real.log (Real.exp 2 / δ) / N} :=
  exposure_joint_bound Q P out hout ℓ hℓm hK hA hℓB hLip a ha J hJm hJ hstab hδ0 hδ1 hη0 hη1

-- thm:sample_propagation (Appendix D), general-schedule sharpness.
example {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {u : W}
    (hu : ‖u‖ = 1) {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) {r ζ v : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hζ : 0 ≤ ζ) (hv : 0 ≤ v) (N T : ℕ) :
    ∃ (𝒢 : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin T → ℝ)))
      (B : ℕ → W →L[ℝ] W) (d ζv η : ℕ → (Fin T → ℝ) → W),
      (∀ t, ‖B t‖ ≤ r) ∧ (∀ ω, d 0 ω = 0) ∧
      (∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω) ∧
      (∀ t, StronglyMeasurable[𝒢 0] (ζv t)) ∧
      (∀ t, ∀ᵐ ω ∂gaussProd T, ‖ζv t ω‖ ≤ ζ / N) ∧
      (∀ t, StronglyMeasurable[𝒢 (t + 1)] (η t)) ∧
      (∀ t, MemLp (η t) 2 (gaussProd T)) ∧
      (∀ t, (gaussProd T)[η t | 𝒢 t] =ᵐ[gaussProd T] 0) ∧
      (∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂gaussProd T ≤ v / N) ∧
      ∫ ω, ‖ema β (fun t => d t ω) T‖ ^ 2 ∂gaussProd T
        = ζ ^ 2 * (∑ s ∈ range T, responseKernel β r T s) ^ 2 / N ^ 2
          + v / N * ∑ s ∈ range T, responseKernel β r T s ^ 2 :=
  temporal_stability_sharp hu hβ0 hβ1 hr0 hr1 hζ hv N T

-- lem:weighted_covariance (Appendix E), `ℝ^d` matrix form, both displays.
example {d : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (hp : ∑ i ∈ s, p i = 1) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ s, p i • Matrix.vecMulVec (x i - z).ofLp (x i - z).ofLp
        - Matrix.vecMulVec (∑ i ∈ s, p i • x i - z).ofLp (∑ i ∈ s, p i • x i - z).ofLp
      = ∑ i ∈ s, p i • Matrix.vecMulVec (x i - ∑ j ∈ s, p j • x j).ofLp
          (x i - ∑ j ∈ s, p j • x j).ofLp ∧
    ∑ i ∈ s, p i • Matrix.vecMulVec (x i - ∑ j ∈ s, p j • x j).ofLp
        (x i - ∑ j ∈ s, p j • x j).ofLp
      = (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s, (p i * p j) • Matrix.vecMulVec (x i - x j).ofLp
          (x i - x j).ofLp :=
  weighted_covariance_matrix s p x hp z

end

/-! ### B.1 and E.7: additional exact finite and asymptotic checks -/

example (D G : ℝ) (hD : 0 ≤ D) (α : ℕ → ℝ) (T : ℕ) :
    clippedPath D G α T T = 0 := by
  simp [clippedPath, min_eq_right hD]

example (β : ℕ → ℝ) (r : ℝ) : ageMoment β r 0 = 0 := by
  simp [ageMoment]

example (β : ℕ → ℝ) (r : ℝ) : chiT β r 1 = (1 - β 0) ^ 2 := by
  simp [chiT, pow_two]

example (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    chiT β r (T + 1) = β T ^ 2 * chiT β r T + (1 - β T) ^ 2
      + 2 * β T * (1 - β T) * r * ageMoment β r T :=
  chiT_succ β r T

end EMA.StatementChecks
