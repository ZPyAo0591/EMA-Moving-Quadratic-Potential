/-
Deterministic (pathwise) inputs of `thm:explicit_history` (appendix C). The theorem itself is
stochastic (inventory phase 4); these are the facts its proof uses that hold for every realized
history, so that phase 4 only has to take expectations.

* `histKernel_nonneg` : `(K_T)_{ij} ≥ 0` (`β ∈ [0,1]`).
* `kernel_quadratic_vec` : vector triangular representation
  `∑_{i,j<T} (K_T)_{ij} ⟪a_i, a_j⟫ = (1-β)/β ∑_{s=1}^T β^{T-s} ‖∑_{i<s} β^{s-i} a_i‖²`
  (`= ‖A K_T^{1/2}‖_F²` for `A = [a_0,…,a_{T-1}]`).
* `kernel_minkowski` : the kernel seminorm satisfies the triangle inequality (the deterministic
  core of `eq:history_mean_noise`).
* `centered_profile_eq`, `centered_profile_tendsto` : the scalar factors of
  `eq:geometry_centered_stationary`.
* `ma_lag`, `ma_update_norm_le`, `ma_histCov`, `ma_weight_sum` : the moving-average example
  `u_t = ε_t - β ε_{t-1}` attaining `eq:geometry_noise_lower` (pathwise part).
* `histMin_le_domain`, `histMin_sq_le` : `c_T ≤ βD²(1-β^{2T})/(2(1+β))` and
  `c_T² ≤ βD²(1-β^{2T})/(2(1+β)) · c_T` pathwise (second part of `eq:explicit_history`
  before expectation).
* `histMin_spectral_le` : pathwise spectral term of `eq:explicit_history_constants`.
* `prediction_constant_step` : the constant-step `O(α²)` remark after `eq:predictive_update_bound`.
-/
import EMA.Geometry.KernelFactors
import EMA.Geometry.PredictionDiversity

namespace EMA

open Finset Filter Topology Real

noncomputable section

lemma histKernel_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (T i j : ℕ) :
    0 ≤ histKernel β T i j :=
  mul_nonneg (pow_nonneg hβ0 _) (sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1))

/-- `∑_{t<T} β^{T-t}(1-β^{T-t}) = ∑_{k=1}^T β^k(1-β^k)` (reindexing, any `β`). -/
lemma centered_profile_reindex (β : ℝ) (T : ℕ) :
    ∑ t ∈ range T, β ^ (T - t) * (1 - β ^ (T - t))
      = ∑ k ∈ Icc 1 T, β ^ k * (1 - β ^ k) := by
  rw [sum_Icc_one_eq_sum_range, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [show T - (T - 1 - k) = k + 1 by have := mem_range.mp hk; omega]

/-- Scalar factors of `eq:geometry_centered_stationary` (`β² ≠ 1`, `β ≠ 1`):
`∑_{k=1}^T β^k(1-β^k) = β(1-β^T)/(1-β) - β²(1-β^{2T})/(1-β²) = β(1-β^T)(1-β^{T+1})/(1-β²)`. -/
theorem centered_profile_eq {β : ℝ} (hβ1 : β ≠ 1) (hβ2 : β ^ 2 ≠ 1) (T : ℕ) :
    ∑ k ∈ Icc 1 T, β ^ k * (1 - β ^ k)
        = β * (1 - β ^ T) / (1 - β) - β ^ 2 * (1 - β ^ (2 * T)) / (1 - β ^ 2) ∧
      ∑ k ∈ Icc 1 T, β ^ k * (1 - β ^ k) = β * (1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) := by
  have htr := kernel_trace_eq hβ2 T
  simp only [histKernel, min_self, max_self] at htr
  rw [centered_profile_reindex] at htr
  refine ⟨?_, htr⟩
  rw [htr]
  have h1 : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have h2 : 1 - β ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ2)
  have h3 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff h2 (mul_ne_zero h1 h2), pow_mul, h3]
  ring

/-- `∑_{k=1}^T β^k(1-β^k) → β/(1-β²)` (`0 ≤ β < 1`), the limit in
`eq:geometry_centered_stationary` (times `α² C`). -/
theorem centered_profile_tendsto {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (fun T => ∑ k ∈ Icc 1 T, β ^ k * (1 - β ^ k)) atTop (𝓝 (β / (1 - β ^ 2))) := by
  have hβ2 : β ^ 2 ≠ 1 := by nlinarith
  have hp : Tendsto (fun T : ℕ => β ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have hp1 : Tendsto (fun T : ℕ => β ^ (T + 1)) atTop (𝓝 0) :=
    hp.comp (tendsto_add_atTop_nat 1)
  have h := (((tendsto_const_nhds (x := β)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hp1)).div_const (1 - β ^ 2)
  simp only [sub_zero, mul_one] at h
  refine h.congr fun T => ?_
  exact ((centered_profile_eq hβ1.ne hβ2 T).2).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector triangular representation of the kernel form (`β ≠ 0`). -/
theorem kernel_quadratic_vec {β : ℝ} (hβ : β ≠ 0) (a : ℕ → E) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j)
      = ((1 - β) / β) * ∑ s ∈ Icc 1 T,
          β ^ (T - s) * ‖∑ i ∈ range s, β ^ (s - i) • a i‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    set L := ∑ i ∈ range (T + 1), β ^ (T + 1 - i) • a i
    have hR : ∑ s ∈ Icc 1 (T + 1), β ^ (T + 1 - s) * ‖∑ i ∈ range s, β ^ (s - i) • a i‖ ^ 2
        = β * ∑ s ∈ Icc 1 T, β ^ (T - s) * ‖∑ i ∈ range s, β ^ (s - i) • a i‖ ^ 2
          + ‖L‖ ^ 2 := by
      rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [show T + 1 - s = (T - s) + 1 by have := (mem_Icc.mp hs).2; omega, pow_succ]; ring
    have hK : ∀ i ∈ range (T + 1), ∀ j ∈ range (T + 1),
        histKernel β (T + 1) i j * inner ℝ (a i) (a j)
          = β * (histKernel β T i j * inner ℝ (a i) (a j))
            + (1 - β) / β * inner ℝ (β ^ (T + 1 - i) • a i) (β ^ (T + 1 - j) • a j) := by
      intro i hi j hj
      rw [histKernel_succ hβ (Nat.lt_succ_iff.mp (mem_range.mp hi))
        (Nat.lt_succ_iff.mp (mem_range.mp hj)), real_inner_smul_left, real_inner_smul_right]
      ring
    have hL2 : ‖L‖ ^ 2 = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
        inner ℝ (β ^ (T + 1 - i) • a i) (β ^ (T + 1 - j) • a j) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [L, sum_inner, inner_sum]
      rw [sum_comm]
    have hB : ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          histKernel β T i j * inner ℝ (a i) (a j)
        = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j) := by
      rw [sum_range_succ]
      have h1 : ∑ j ∈ range (T + 1), histKernel β T T j * inner ℝ (a T) (a j) = 0 :=
        sum_eq_zero fun j hj => by
          rw [histKernel_self_right β T j (Nat.lt_succ_iff.mp (mem_range.mp hj)), zero_mul]
      rw [h1, add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_range_succ, histKernel_comm β T i T,
        histKernel_self_right β T i (mem_range.mp hi).le, zero_mul, add_zero]
    calc ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          histKernel β (T + 1) i j * inner ℝ (a i) (a j)
        = β * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
            histKernel β T i j * inner ℝ (a i) (a j) + (1 - β) / β * ‖L‖ ^ 2 := by
          rw [hL2, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j hj => hK i hi j hj
      _ = _ := by rw [hB, ih, hR]; ring

/-- The kernel form as a weighted sum of squared norms with nonnegative weights. -/
lemma kernel_form_eq_weighted {β : ℝ} (hβ : β ≠ 0) (a : ℕ → E) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j)
      = ∑ s ∈ Icc 1 T, ((1 - β) / β * β ^ (T - s))
          * ‖∑ i ∈ range s, β ^ (s - i) • a i‖ ^ 2 := by
  rw [kernel_quadratic_vec hβ, mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- Nonnegativity of the vector kernel form (`0 < β ≤ 1`). -/
theorem kernel_form_nonneg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (a : ℕ → E) (T : ℕ) :
    0 ≤ ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j) := by
  rw [kernel_form_eq_weighted hβ0.ne']
  exact sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) hβ0.le) (pow_nonneg hβ0.le _)) (sq_nonneg _)

/-- Minkowski for the kernel seminorm `(∑ (K_T)_{ij}⟪a_i,a_j⟫)^{1/2} = ‖A K_T^{1/2}‖_F`
(`0 < β ≤ 1`): the deterministic triangle inequality behind `eq:history_mean_noise`. -/
theorem kernel_minkowski {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (a b : ℕ → E) (T : ℕ) :
    √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i + b i) (a j + b j))
      ≤ √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j))
        + √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (b i) (b j)) := by
  have h := kernel_form_eq_weighted hβ0.ne' (fun i => a i + b i) T
  rw [h, kernel_form_eq_weighted hβ0.ne' a T, kernel_form_eq_weighted hβ0.ne' b T]
  have e : ∀ s, ∑ i ∈ range s, β ^ (s - i) • (a i + b i)
      = ∑ i ∈ range s, β ^ (s - i) • a i + ∑ i ∈ range s, β ^ (s - i) • b i := by
    intro s; rw [← sum_add_distrib]; simp only [smul_add]
  simp only [e]
  exact weighted_minkowski (Icc 1 T) (fun s => (1 - β) / β * β ^ (T - s))
    (fun s _ => mul_nonneg (div_nonneg (by linarith) hβ0.le) (pow_nonneg hβ0.le _))
    (fun s => ∑ i ∈ range s, β ^ (s - i) • a i) (fun s => ∑ i ∈ range s, β ^ (s - i) • b i)

/-! ### The moving-average example attaining `eq:geometry_noise_lower` -/

/-- `u_t = ε_t - β ε_{t-1}` with `ε_{-1} = 0`. -/
def maUpdate (β : ℝ) (ε : ℕ → E) : ℕ → E
  | 0 => ε 0
  | t + 1 => ε (t + 1) - β • ε t

/-- `w̃_{t+1} - w_{t+1} = αβ ε_t` for constant `α` (from `eq:tracking_recursion`). -/
theorem ma_lag (β : ℝ) (w₀ : E) (α : ℝ) (ε : ℕ → E) (t : ℕ) :
    lag β (online w₀ (fun _ => α) (maUpdate β ε)) (t + 1) = (α * β) • ε t := by
  induction t with
  | zero =>
    rw [lag_online_succ, lag_zero, zero_add, maUpdate, smul_smul, mul_comm]
  | succ t ih =>
    rw [lag_online_succ, ih, maUpdate]
    module

/-- The conditional-mean part `-β ε_{t-1}` of `u_t` cancels the previous lag:
`(w̃_t - w_t) + α(-β ε_{t-1}) = 0` for `t ≥ 1` (and trivially at `t = 0`). -/
theorem ma_lag_cancel (β : ℝ) (w₀ : E) (α : ℝ) (ε : ℕ → E) (t : ℕ) :
    lag β (online w₀ (fun _ => α) (maUpdate β ε)) (t + 1) + α • (-(β • ε t)) = 0 := by
  rw [ma_lag]; module

/-- `‖ε_t‖ ≤ G/(1+β)` for all `t` implies `‖u_t‖ ≤ G` (`β ≥ 0`). -/
theorem ma_update_norm_le {β G : ℝ} (hβ0 : 0 ≤ β) (ε : ℕ → E)
    (hε : ∀ t, ‖ε t‖ ≤ G / (1 + β)) (t : ℕ) : ‖maUpdate β ε t‖ ≤ G := by
  have h1 : 0 < 1 + β := by linarith
  have hG : 0 ≤ G := by
    have := (norm_nonneg _).trans (hε 0)
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr h1))
  cases t with
  | zero =>
    calc ‖maUpdate β ε 0‖ = ‖ε 0‖ := rfl
      _ ≤ G / (1 + β) := hε 0
      _ ≤ G := div_le_self hG (by linarith)
  | succ t =>
    calc ‖maUpdate β ε (t + 1)‖ = ‖ε (t + 1) - β • ε t‖ := rfl
      _ ≤ ‖ε (t + 1)‖ + ‖β • ε t‖ := norm_sub_le _ _
      _ = ‖ε (t + 1)‖ + β * ‖ε t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]
      _ ≤ G / (1 + β) + β * (G / (1 + β)) :=
          add_le_add (hε _) (mul_le_mul_of_nonneg_left (hε _) hβ0)
      _ = G := by field_simp

/-- `Σ_T = α²β(1-β) ∑_{t<T} β^{T-1-t} ε_t ε_tᵀ` for the moving-average updates (`β ≠ 0`). -/
theorem ma_histCov {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℝ) (ε : ℕ → E) (T : ℕ) :
    histCov β (online w₀ (fun _ => α) (maUpdate β ε)) T
      = (α ^ 2 * β * (1 - β)) • ∑ t ∈ range T, β ^ (T - 1 - t) • outer (ε t) := by
  rw [geometry_tracking hβ, sum_Icc_one_eq_sum_range (fun t =>
    β ^ (T - t) • outer (lag β (online w₀ (fun _ => α) (maUpdate β ε)) t)) T]
  simp only [ma_lag, outer_smul, smul_sum, smul_smul]
  refine sum_congr rfl fun t _ => ?_
  rw [show T - (t + 1) = T - 1 - t by omega]
  congr 1
  field_simp

/-- `(1-β) ∑_{t<T} β^{T-1-t} = 1 - β^T`; hence if every `ε_tε_tᵀ` is replaced by `C`,
`α²β(1-β) ∑_{t<T} β^{T-1-t} C = α²β(1-β^T) C`. -/
theorem ma_weight_sum (β : ℝ) (T : ℕ) :
    (1 - β) * ∑ t ∈ range T, β ^ (T - 1 - t) = 1 - β ^ T := by
  rw [← sum_range_reflect]
  have : ∀ k ∈ range T, β ^ (T - 1 - (T - 1 - k)) = β ^ k := fun k hk => by
    rw [show T - 1 - (T - 1 - k) = k by have := mem_range.mp hk; omega]
  rw [sum_congr rfl this, mul_comm, geom_sum_mul_neg]

/-! ### Pathwise bounds on `c_T` -/

/-- `c_T ≤ βD²(1-β^{2T})/(2(1+β))` under `‖w_i - w_j‖ ≤ D` (`i, j ≤ T`, `β ∈ [0,1]`). -/
theorem histMin_le_domain {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ) {D : ℝ}
    (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    histMin β w T ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)) := by
  have h := geometry_domain_trace hβ0 hβ1 w T hD
  calc histMin β w T ≤ (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β)) / 2 := by linarith
    _ = _ := by rw [div_div, mul_comm (1 + β) 2]

/-- Pathwise form of the second inequality of `eq:explicit_history`:
`c_T² ≤ βD²(1-β^{2T})/(2(1+β)) · c_T`. -/
theorem histMin_sq_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ) {D : ℝ}
    (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    histMin β w T ^ 2 ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)) * histMin β w T := by
  have h := histMin_le_domain hβ0 hβ1 w T hD
  have h0 := histMin_nonneg hβ0 hβ1 w T
  rw [sq]
  exact mul_le_mul_of_nonneg_right h h0

/-- Pathwise spectral term of `eq:explicit_history_constants` (finite-dimensional `E`,
bounded updates `‖u_t‖ ≤ G`): `c_T ≤ ½ (1-β)G²/(1+β-2√β cos θ_T) ∑_{t<T} α_t²β^{T-t}`. -/
theorem histMin_spectral_le [FiniteDimensional ℝ E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {G : ℝ} (hu : ∀ t, ‖u t‖ ≤ G) {T : ℕ} (hT : 1 ≤ T)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0) :
    histMin β (online w₀ α u) T
      ≤ (1 / 2) * ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ)
          * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)) := by
  have hup := geometry_spectral_upper hβ0 hβ1 w₀ α u hT (root_mem_Ioo_zero hT hθ) hroot
  have hk := spec_const_pos hβ0 hβ1 (cos_le_one θ)
  have htr := trace_le_of_loewner (isSymm_histCov _ _ _)
    (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) hup
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_updateEnergy, smul_eq_mul,
    trace_histCov] at htr
  have hG : 0 ≤ G := (norm_nonneg _).trans (hu 0)
  have hsum : ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2
      ≤ G ^ 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (hu t) 2
    have h0 : 0 ≤ α t ^ 2 * β ^ (T - t) := by positivity
    nlinarith
  have h1β : 0 ≤ 1 - β := by linarith
  have := mul_le_mul_of_nonneg_left hsum (mul_nonneg (inv_nonneg.mpr hk.le) h1β)
  have e1 : (1 + β - 2 * √β * cos θ)⁻¹ * ((1 - β) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2)
      = (1 + β - 2 * √β * cos θ)⁻¹ * (1 - β)
        * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2 := by ring
  have e2 : (1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)
      = (1 + β - 2 * √β * cos θ)⁻¹ * (1 - β) * (G ^ 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)) := by
    rw [div_eq_mul_inv]; ring
  rw [e1] at htr
  rw [e2]
  linarith

/-- Constant-step `O(α²)` remark after `eq:predictive_update_bound`: under the global Jacobian
condition (`M ≥ 0`), constant `α ≥ 0` and `‖u_t‖ ≤ G`,
`‖f(w̃_T) - f̄_T‖ ≤ M α²G²β(1-β^T)³/(2(1-β)²)`. -/
theorem prediction_constant_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) {α G : ℝ} (hα : 0 ≤ α) (u : ℕ → E)
    (hu : ∀ t, ‖u t‖ ≤ G) (T : ℕ) {f : E → F} {J : E → E →L[ℝ] F} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z ∈ convexHull ℝ (histSet (online w₀ (fun _ => α) u) T),
      HasFDerivWithinAt f (J z) (convexHull ℝ (histSet (online w₀ (fun _ => α) u) T)) z)
    (hJ : ∀ a ∈ convexHull ℝ (histSet (online w₀ (fun _ => α) u) T),
      ∀ b ∈ convexHull ℝ (histSet (online w₀ (fun _ => α) u) T), ‖J a - J b‖ ≤ M * ‖a - b‖) :
    ‖f (ema β (online w₀ (fun _ => α) u) T) - predAvg β f (online w₀ (fun _ => α) u) T‖
      ≤ M * α ^ 2 * G ^ 2 * β * (1 - β ^ T) ^ 3 / (2 * (1 - β) ^ 2) := by
  have h1 := (predictive_memory_global hβ0.le hβ1.le _ T hf hJ).1
  obtain ⟨h2, h3⟩ := geometry_constant_exact_bound hβ0 hβ1 w₀ hα u hu T
  have hc : histMin β (online w₀ (fun _ => α) u) T
      ≤ α ^ 2 * β * G ^ 2 * (1 - β ^ T) ^ 3 / (1 - β) ^ 2 / 2 := by linarith
  calc _ ≤ M * histMin β (online w₀ (fun _ => α) u) T := h1
    _ ≤ M * (α ^ 2 * β * G ^ 2 * (1 - β ^ T) ^ 3 / (1 - β) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hc hM
    _ = _ := by
        have : (1 - β) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
        field_simp

end

end EMA
