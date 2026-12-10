/-
Sanity checks that the shared definitions mean what the paper says (index conventions,
`t = 0` and boundary cases).
-/
import EMA
import External.NguyenCung2026

namespace EMA.StatementChecks

open Finset

-- `q_{0,0} = 1` and `q_{T,0} = β^T`.
example (β : ℝ) : weight β 0 0 = 1 := by simp
example (β : ℝ) (T : ℕ) : weight β T 0 = β ^ T := by simp

-- `q_{2,1} = (1-β)β` and `q_{2,2} = 1-β`.
example (β : ℝ) : weight β 2 1 = (1 - β) * β := by simp [weight]
example (β : ℝ) : weight β 2 2 = 1 - β := by simp [weight]

-- `w_1 = w_0 - α_0 u_0`, `w̃_0 = w_0`, `w̃_1 = β w_0 + (1-β) w_1`.
example (w₀ : ℝ) (α : ℕ → ℝ) (u : ℕ → ℝ) : online w₀ α u 1 = w₀ - α 0 * u 0 := by
  simp [online_succ]
example (β : ℝ) (w : ℕ → ℝ) : ema β w 0 = w 0 := rfl
example (β : ℝ) (w : ℕ → ℝ) : ema β w 1 = β * w 0 + (1 - β) * w 1 := by
  simp [ema_succ]

-- Edge case `β = 0`: the EMA is the online iterate itself.
example (w : ℕ → ℝ) (t : ℕ) : ema 0 w t = w t := by
  cases t <;> simp [ema_succ]

-- Edge case `β = 1`: the EMA freezes at `w_0`.
example (w : ℕ → ℝ) (t : ℕ) : ema 1 w t = w 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ema_succ, ih]

-- `T = 0` in `eq:lag_expansion`: the lag vanishes (empty sum).
example (β w₀ : ℝ) (α : ℕ → ℝ) (u : ℕ → ℝ) : lag β (online w₀ α u) 0 = 0 := by simp

-- The quadratic potential with `H = I` is `½‖z - c‖²`.
example (c z : EuclideanSpace ℝ (Fin 3)) :
    quadPot (ContinuousLinearMap.id ℝ _) c z = (1 / 2) * ‖z - c‖ ^ 2 := quadPot_id c z

-- The response kernel at `k = 0` is `1 - β`.
example (β r : ℝ) : responseKernel β r 0 = 1 - β := by simp [responseKernel]

/-! Optimizer conventions (Property A.5). -/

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

-- `sign 0 = 0`.
example : signUpdate (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
  funext j; simp [signUpdate]

-- `pol 0 = 0`.
example : pol (0 : Matrix (Fin 2) (Fin 3) ℝ) = 0 := pol_zero

-- Weight partial sums: `q_{T,0} + q_{T,1} = β^{T-1}` for `T ≥ 1`.
example (β : ℝ) : weight β 3 0 + weight β 3 1 = β ^ 2 := by
  have := weight_partial_sum β (T := 3) (s := 1) (by norm_num)
  simpa [Finset.sum_range_succ] using this

/-! Historical geometry and predictive memory (Appendix C). -/

-- `T = 0`: `Σ_0 = 0` and `E_0 = 0` (empty sum), so every Loewner bound is trivial there.
example (β : ℝ) (w : ℕ → ℝ) : histCov β w 0 = 0 := histCov_zero β w
example (β : ℝ) (α : ℕ → ℝ) (u : ℕ → ℝ) : updateEnergy β α u 0 = 0 := by simp [updateEnergy]

-- `T = 1`: `Σ_1 = E_1` exactly; both spectral constants equal `1` at `T = 1`.
example {β : ℝ} (hβ : β ≠ 0) (w₀ : EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 3)) :
    histCov β (online w₀ α u) 1 = updateEnergy β α u 1 := geometry_T_one hβ w₀ α u

-- `(K_1)_{00} = β(1-β)` and `(K_T)_{T-1,T-1} = β(1-β)` (the diagonal entry of the newest update).
example (β : ℝ) : histKernel β 1 0 0 = β * (1 - β) := by simp [histKernel]
example (β : ℝ) (T : ℕ) : histKernel β (T + 1) T T = β * (1 - β) := by
  simp [histKernel]

-- The sequence `s_t`: `s_2 = 2c`, `s_3 = 4c² - 1`, and `c = 1` gives `s_t = t`.
example (c : ℝ) : chebS c 3 = 4 * c ^ 2 - 1 := by simp [chebS_succ_succ]; ring
example : chebS 1 3 = 3 := by simp [chebS_succ_succ]; norm_num

-- `cos(π/T)` at `T = 1` is `-1`, so `c > cos(π/1)` means `c > -1`.
example : Real.cos (Real.pi / (1 : ℕ)) = -1 := by simp

-- Dimension instance: the theorem applies verbatim to `ℝ^1 = ℝ` and to `ℝ^d`.
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 1 ≤ T) :=
  geometry_energy (E := ℝ) hβ0 hβ1 hT
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℕ → EuclideanSpace ℝ (Fin 4)) (T : ℕ) :=
  historical_covariance hβ0 hβ1 w T

-- The prediction average at `T = 0` is `f(w_0)` and affine predictors have no discrepancy.
example (β : ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) : predAvg β f w 0 = f (w 0) := predAvg_zero β f w

/-! Deterministic response and correlation kernels (Appendix E). -/

-- `χ_0 = 0` (empty double sum) and `χ_1 = (1-β)²` (single diagonal term, `r^0 = 1`).
example (β r : ℝ) : chiT β r 0 = 0 := by simp [chiT]
example (β r : ℝ) : chiT β r 1 = (1 - β) ^ 2 := by simp [chiT]

-- `r = 0` keeps only the diagonal (`0^0 = 1`): `χ_2(β,0) = (1-β)²(1+β²)`.
example (β : ℝ) : chiT β 0 2 = (1 - β) ^ 2 * (1 + β ^ 2) := by
  simp [chiT, Finset.sum_range_succ]

-- The limit at `r = 1` is `χ(β,1) = 1`, as stated after `thm:dataset_memory`.
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : chiLim β 1 = 1 := by
  unfold chiLim
  have : (1 - β) ≠ 0 := by linarith
  have : (1 + β) ≠ 0 := by linarith
  field_simp

-- `ρ_T(1) = 1`, `ρ_0(r) = 1`, and `h_k(β, 0) = (1-β)β^k` (`0^0 = 1`).
example (β : ℝ) (T : ℕ) : rhoT β 1 T = 1 := by simp [rhoT, weight_sum]
example (β r : ℝ) : rhoT β r 0 = 1 := by simp [rhoT]
example (β : ℝ) (k : ℕ) : responseKernel β 0 k = (1 - β) * β ^ k := by
  simp [responseKernel, Finset.sum_range_succ']

-- The `r = 0` second mass is `(1-β)/(1+β) = ∑ (1-β)² β^{2k}`.
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasSum (fun k => responseKernel β 0 k ^ 2) ((1 - β) / (1 + β)) := by
  have := response_mass hβ0 hβ1 le_rfl zero_lt_one
  simpa using this

-- `range Σ_0 = span ∅ = 0` (`T = 0`, no updates yet).
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range (histCov β (online w₀ α u) 0 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ := by
  rw [range_histCov hβ0 hβ1 w₀ u 0 (fun t ht => absurd ht (Nat.not_lt_zero t))]
  simp

-- `eq:dispersion_energy` at `T = 1`: `tr Σ_1 = β(1-β) α_0² ‖u_0‖²` (`ℓ_0 = 0`).
example (β : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ _ (histCov β (online w₀ α u) 1 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      = β * (1 - β) * (α 0 ^ 2 * ‖u 0‖ ^ 2) := by
  rw [dispersion_energy]; simp

-- `eq:scalar_response` with `t = 1`: `z_1 ≤ k_0` (empty product).
example (z k r : ℕ → ℝ) (hr : ∀ t, 0 ≤ r t) (hz0 : z 0 = 0)
    (hrec : ∀ t, z (t + 1) ≤ r t * z t + k t) : z 1 ≤ k 0 := by
  have h := scalar_response z k r hr hz0 hrec 1
  rwa [Finset.sum_range_one, show Finset.Ioo 0 1 = (∅ : Finset ℕ) by decide,
    Finset.prod_empty, mul_one] at h

/-! Dispersion, eigenvalue, and diversity checks. -/

-- Eigenvalue corollary in the paper's `ℝ^d` (`d = 3`, eigenvalue index `k : Fin 3`, decreasing).
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 3)) {T : ℕ} (hT : 1 ≤ T) (k : Fin 3) :=
  geometry_eigenvalue_bounds hβ0 hβ1 w₀ α u hT (finrank_euclideanSpace_fin) k

-- Restart at `T₀ = T` is the identity (empty sum, `β^0 = 1`), and at `T₀ = 0` the initial
-- defect vanishes: `f̄_0 = f(w̃_0) = f(w_0)`.
example (β : ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) : predAvg β f w 0 - f (ema β w 0) = 0 := by
  simp [ema]

-- Single-point history (`T = 0`): the prediction diversity is `0`.
example (β : ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) : predDiv β f w 0 = 0 := by
  simp [predDiv]

-- Centered profile: `T = 0` gives `0`, `T = 1` gives `β(1-β)` (`= (K_1)_{00}`).
example (β : ℝ) : ∑ k ∈ Finset.Icc 1 0, β ^ k * (1 - β ^ k) = 0 := by simp
example (β : ℝ) : ∑ k ∈ Finset.Icc 1 1, β ^ k * (1 - β ^ k) = β * (1 - β) := by simp

-- Moving-average example at `t = 0`: `u_0 = ε_0` (`ε_{-1} = 0`) and `w̃_1 - w_1 = αβ ε_0`.
example (β α : ℝ) (w₀ : ℝ) (ε : ℕ → ℝ) :
    maUpdate β ε 0 = ε 0 ∧ lag β (online w₀ (fun _ => α) (maUpdate β ε)) 1 = (α * β) • ε 0 :=
  ⟨rfl, ma_lag β w₀ α ε 0⟩

-- The kernel seminorm of the zero family is `0` (`T` arbitrary).
example (β : ℝ) (T : ℕ) :
    ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range T,
      histKernel β T i j * inner ℝ ((fun _ => (0 : EuclideanSpace ℝ (Fin 2))) i)
        ((fun _ => (0 : EuclideanSpace ℝ (Fin 2))) j) = 0 := by simp

/-! Tracking asymptotics and response-mass identities. -/

-- Half-life at `β = 1/2` is one step: `⌈log(1/2)/log(1/2)⌉ = 1`.
example : ⌈Real.log (1 / 2) / Real.log (1 / 2)⌉₊ = 1 := by
  rw [div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  simp

-- The sharpness profile vanishes from `t = T` on, so `w_T = 0` in the domain example.
example (D G : ℝ) (hD : 0 ≤ D) (α : ℕ → ℝ) (T : ℕ) : domainProfile D G α T T = 0 :=
  domainProfile_of_le hD α le_rfl

-- Constant increments: `w̃_1 - w_1 = β g` (one step, `β ≠ 1`).
example {β : ℝ} (hβ : β ≠ 1) (w₀ g : ℝ) (α u : ℕ → ℝ) (hg : ∀ t, α t • u t = g) :
    lag β (online w₀ α u) 1 = β • g := by
  rw [lag_const_increment hβ w₀ α u g hg]
  have : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  congr 1; field_simp

-- `eq:response_first_mass` middle expression at `T = 1`: `h_0 = q_{1,1} · 1 = 1 - β`.
example (β r : ℝ) : ∑ k ∈ Finset.range 1, responseKernel β r k
    = ∑ t ∈ Finset.Icc 1 1, weight β 1 t * ∑ j ∈ Finset.range t, r ^ j :=
  response_first_mass_middle β r 1

-- Separated diagonal at `T = 1`: the off-diagonal sum `∑_{j=1}^{0}` is empty.
example (β r : ℝ) : (Finset.Ico 1 1).sum (fun j : ℕ => (β * r) ^ j) = 0 := by simp

-- Double series at `r = 1` (perfect correlation): `(1-β)² ∑_{s,t≥0} β^{s+t} = 1`.
example {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    (1 - β) ^ 2 * ∑' p : ℕ × ℕ, β ^ (p.1 + p.2) * (1 : ℝ) ^ (Int.natAbs ((p.1 : ℤ) - p.2))
      = 1 := by
  rw [(chi_double_series h0 h1 zero_le_one le_rfl).1.2, chiLim]
  have : 1 + β ≠ 0 := by linarith
  have : 1 - β ≠ 0 := by linarith
  field_simp

-- Double series at `r = 0` (only the diagonal survives, `0^0 = 1`): value `(1-β)/(1+β)`.
example {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    (1 - β) ^ 2 * ∑' p : ℕ × ℕ, β ^ (p.1 + p.2) * (0 : ℝ) ^ (Int.natAbs ((p.1 : ℤ) - p.2))
      = (1 - β) / (1 + β) := by
  rw [(chi_double_series h0 h1 le_rfl zero_le_one).1.2, chiLim]
  simp

/-! Matrix forms and coefficient sharpness checks. -/

-- Matrix form applies verbatim to `ℝ^3` (`d = 3 ≥ 1`).
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 1 ≤ T) :=
  geometry_energy_matrix (d := 3) (by norm_num) hβ0 hβ1 hT

-- `T = 1`, matrix form: `Σ_1 = E_1` as `3 × 3` matrices.
example {β : ℝ} (hβ : β ≠ 0) (w₀ : EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 3)) :
    histCovMat β (online w₀ α u) 1 = updateEnergyMat β α u 1 := by
  rw [histCovMat_eq, updateEnergyMat_eq, geometry_T_one hβ w₀ α u]

-- `T = 0`, matrix form: `Σ_0 = 0` and `U_0 K_0 U_0ᵀ` is the zero `d × d` matrix (empty `T`).
example (β : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) : histCovMat β w 0 = 0 := by
  rw [histCovMat_eq, histCov_zero]; simp [opMat]
example (α : ℕ → ℝ) (β : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2)) :
    updMat α u 0 * kernelMat β 0 * (updMat α u 0).transpose = 0 := by
  ext a b; simp [Matrix.mul_apply]

-- `K_1 = [β(1-β)]` is positive definite for `0 < β < 1`.
example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : (kernelMat β 1).PosDef := kernelMat_posDef hβ0 hβ1 1
example (β : ℝ) : kernelMat β 1 0 0 = β * (1 - β) := by simp [kernelMat, histKernel]

-- Non-vacuity of the coefficient-optimality statements: the history `w_t = t` in `ℝ` with
-- `β = 1/2`, `T = 1` has `c_1 = 1/8 > 0`.
example : histMin (1 / 2 : ℝ) (fun t : ℕ => (t : ℝ)) 1 = 1 / 8 := by
  rw [histMin_eq]
  simp [Finset.sum_range_succ, weight, ema_succ]
  norm_num

/-! Stochastic layer checks. -/

-- the uniform law on permutations is a probability measure (lem:reshuffle_memory)
example : MeasureTheory.IsProbabilityMeasure (unifPerm 3) := inferInstance
-- remark after eq:reshuffle_concentration: equal within-epoch weights give zero epoch variance
example (c : ℝ) : epochVar (n := 1) (N := 2) (fun _ _ => c) = 0 := by
  simp [epochVar, Fin.sum_univ_two]; ring
-- the replace-one swap exchanges `Z_i` and `Z'_i` and leaves other coordinates fixed
example (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (swapCoord 0 x).1 0 = x.2 0 ∧ (swapCoord 0 x).2 0 = x.1 0 ∧ (swapCoord 0 x).1 1 = x.1 1 := by
  simp [swapCoord]
-- empirical risk with one sample is the sample loss
example (ℓ : ℝ → ℝ → ℝ) (Z : Fin 1 → ℝ) (w : ℝ) : empRisk ℓ Z w = ℓ w (Z 0) := by
  simp [empRisk]

/-! Signed generalization gap checks (`thm:explicit_signed_gap`). -/

-- Non-vacuity of `SchedUniform` (independent uniform sampling with replacement): the canonical
-- i.i.d. model `(Unif(Fin 3)^2)^ℕ` with a deterministic initialization satisfies it.
example : SchedUniform (MeasureTheory.Measure.infinitePi fun _ : ℕ => unifPi 2 3)
    (fun _ : ℕ → Fin 2 → Fin 3 => (0 : ℝ)) (fun θ t => θ t) :=
  schedUniform_iid 0
-- each index is drawn `b/N` times per batch on average and the count has variance
-- `(b/N)(1-1/N)`: here `b = 2`, `N = 3`
example : ∫ J, drawCount J (0 : Fin 3) ∂unifPi 2 3 = 2 * (3 : ℝ)⁻¹ := integral_drawCount 0
example : ∫ J, drawCount J (0 : Fin 3) ^ 2 ∂unifPi 2 3
    = (2 * (3 : ℝ)⁻¹) ^ 2 + 2 * (3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹) := integral_drawCount_sq 0
-- `T = 0`: the weighted pair moment vanishes, `1 - 2ρ_0(r) + ρ_0(r²) = 0 = 1 - ρ_0(r²)`
example (β r : ℝ) : 1 - 2 * rhoT β r 0 + rhoT β (r ^ 2) 0 = 0 ∧ 1 - rhoT β (r ^ 2) 0 = 0 := by
  simp [rhoT, weight]; ring

-- Exposure-based generalization checks (`thm:independent_exposure_bound`).
-- `batchOrder` enumerates draws in batch order: with `b = 3`, draw `s = 4` is draw `1` of batch `1`.
example (sched : ℕ → Fin 3 → Fin 5) : batchOrder (T := 2) sched 4 = sched 1 1 := rfl
example (sched : ℕ → Fin 3 → Fin 5) : batchOrder (T := 2) sched 2 = sched 0 2 := rfl
-- `p_δ = log(e²/δ) = 2 + log(1/δ)`
example {δ : ℝ} (hδ : 0 < δ) : pDelta δ = 2 + Real.log (1 / δ) := by
  unfold pDelta
  rw [div_eq_mul_one_div, Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp]

-- External stability concentration check (`External.NguyenCung2026`).
-- is satisfiable (indeed true) for every probability measure and every `N ≥ 1`:
example : StabilityConcentration (MeasureTheory.Measure.dirac (0 : ℝ)) 3 :=
  stabilityConcentration_holds _
-- ... and `N ≥ 1` is necessary for the literal statement (with `N = 0` the threshold is `0`
-- because `0⁻¹ = 0` in Lean, while the gap of `F ≡ 1` is `1`); datasets always have `N ≥ 1`.
example : ¬ StabilityConcentration (MeasureTheory.Measure.dirac (0 : ℝ)) 0 := by
  intro h
  have := h (fun _ _ => 1) 1 (fun _ => 0) (1 / 2) measurable_const (fun _ _ => by norm_num)
    (fun i => i.elim0) (by norm_num) (by norm_num)
  simp at this
  norm_num at this
-- the constant in Theorem 1: `(15p/2 + 9p/(p-2))^{p-1} ≤ (15p/2)^p` at `p = 3`
example : (15 * (3 : ℝ) / 2 + 9 * 3 / (3 - 2)) ^ ((3 : ℝ) - 1) ≤ (15 * 3 / 2) ^ (3 : ℝ) :=
  moment_constant_le le_rfl

end EMA.StatementChecks
