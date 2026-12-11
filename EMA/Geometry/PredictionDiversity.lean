/-
Weighted prediction diversity and the prediction-defect restart (appendix C, proof of
`thm:predictive_memory`). These are material claims from the proof, not separate results.

Fix the input `x`; `f : E → F` is `w ↦ f(x;w)`, `J z` its parameter Jacobian. `F` is a real inner
product space (paper: `ℝ^k` with the Euclidean norm). Write `w̃ = w̃_T`, `f̄ = f̄_T`,
`J̃ = J(w̃_T)`.

* `weighted_minkowski`, `abs_sqrt_weighted_sub_le` : Minkowski / reverse triangle inequality in
  the weighted product space `(∑ pᵢ ‖·‖²)^{1/2}` (nonnegative weights).
* `weighted_var_eq` : `∑ pᵢ‖rᵢ - r̄‖² = ∑ pᵢ‖rᵢ‖² - ‖r̄‖²` (`∑ pᵢ = 1`), the trace form of
  `lem:weighted_covariance` used in the second step.
* `prediction_diversity_geometry` : the three inequalities of `eq:prediction_diversity_geometry`,
  with the linearized diversity `tr(J̃ Σ_T J̃ᵀ)` written as `∑ q_{T,t} ‖J̃(w_t - w̃)‖²`.
* `trace_comp_histCov_comp_adjoint` : `tr(J Σ_T Jᵀ) = ∑ q_{T,t} ‖J(w_t - w̃_T)‖²` (finite dim).
* `prediction_diversity_domain` : under `ass:bounded_domain` the last expression is
  `≤ M D √(c_T/2)`.
* `affine_diversity_eq`, `affine_diversity_kernel` : for affine predictors the actual and
  linearized diversities coincide, and equal `∑_{i,j<T} α_iα_j (K_T)_{ij} ⟪A u_i, A u_j⟫`
  (`= ‖A U_T K_T^{1/2}‖_F²`).
* `prediction_defect_restart` : `eq:prediction_defect_restart` for every `0 ≤ T₀ ≤ T`.
-/
import EMA.Geometry.PredictiveMemory
import EMA.Geometry.Kernel
import EMA.Geometry.Dispersion

namespace EMA

open Finset

noncomputable section

section Restart

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `eq:prediction_defect_restart`: for `0 ≤ T₀ ≤ T` (any `β`, any `f`, any history),
`f̄_T - f(w̃_T) = β^{T-T₀}(f̄_{T₀} - f(w̃_{T₀}))
  + ∑_{t=T₀}^{T-1} β^{T-1-t} [β f(w̃_t) + (1-β) f(w_{t+1}) - f(w̃_{t+1})]`. -/
theorem prediction_defect_restart (β : ℝ) (f : E → F) (w : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    predAvg β f w T - f (ema β w T)
      = β ^ (T - T₀) • (predAvg β f w T₀ - f (ema β w T₀))
        + ∑ t ∈ Ico T₀ T, β ^ (T - 1 - t)
            • (β • f (ema β w t) + (1 - β) • f (w (t + 1)) - f (ema β w (t + 1))) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    have hrec : predAvg β f w (T + 1) - f (ema β w (T + 1))
        = β • (predAvg β f w T - f (ema β w T))
          + (β • f (ema β w T) + (1 - β) • f (w (T + 1)) - f (ema β w (T + 1))) := by
      rw [predAvg_succ]; module
    rw [hrec, ih, sum_Ico_succ_top hT, smul_add, smul_smul, smul_sum,
      show T + 1 - 1 - T = 0 by omega, pow_zero, one_smul,
      show T + 1 - T₀ = (T - T₀) + 1 by omega, pow_succ, mul_comm (β ^ (T - T₀)) β, add_assoc]
    congr 2
    refine sum_congr rfl fun t ht => ?_
    rw [smul_smul]
    congr 1
    have := (mem_Ico.mp ht).2
    rw [show T + 1 - 1 - t = (T - 1 - t) + 1 by omega, pow_succ, mul_comm]

end Restart

section Weighted

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Minkowski in the weighted product space: `‖x+y‖_p ≤ ‖x‖_p + ‖y‖_p` with
`‖x‖_p = (∑ pᵢ ‖xᵢ‖²)^{1/2}`, `pᵢ ≥ 0` (any normed space). -/
theorem weighted_minkowski {G : Type*} [SeminormedAddCommGroup G] {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (x y : ι → G) :
    √(∑ i ∈ s, p i * ‖x i + y i‖ ^ 2)
      ≤ √(∑ i ∈ s, p i * ‖x i‖ ^ 2) + √(∑ i ∈ s, p i * ‖y i‖ ^ 2) := by
  set X := ∑ i ∈ s, p i * ‖x i‖ ^ 2
  set Y := ∑ i ∈ s, p i * ‖y i‖ ^ 2
  have hX : 0 ≤ X := sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hY : 0 ≤ Y := sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hcs : ∑ i ∈ s, p i * (‖x i‖ * ‖y i‖) ≤ √X * √Y := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(p i) * ‖x i‖) (fun i => √(p i) * ‖y i‖)
    have e1 : ∀ i ∈ s, √(p i) * ‖x i‖ * (√(p i) * ‖y i‖) = p i * (‖x i‖ * ‖y i‖) := by
      intro i hi
      have := Real.mul_self_sqrt (hp i hi)
      linear_combination (‖x i‖ * ‖y i‖) * this
    have e2 : ∀ (z : ι → G), ∀ i ∈ s, (√(p i) * ‖z i‖) ^ 2 = p i * ‖z i‖ ^ 2 := by
      intro z i hi
      rw [mul_pow, Real.sq_sqrt (hp i hi)]
    rw [sum_congr rfl e1, sum_congr rfl (e2 x), sum_congr rfl (e2 y)] at h
    rw [← Real.sqrt_mul hX]
    calc _ ≤ |∑ i ∈ s, p i * (‖x i‖ * ‖y i‖)| := le_abs_self _
      _ = √((∑ i ∈ s, p i * (‖x i‖ * ‖y i‖)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(X * Y) := Real.sqrt_le_sqrt h
  have h1 : ∑ i ∈ s, p i * ‖x i + y i‖ ^ 2 ≤ (√X + √Y) ^ 2 := by
    calc ∑ i ∈ s, p i * ‖x i + y i‖ ^ 2
        ≤ ∑ i ∈ s, p i * (‖x i‖ + ‖y i‖) ^ 2 :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (hp i hi)
      _ = X + 2 * ∑ i ∈ s, p i * (‖x i‖ * ‖y i‖) + Y := by
          simp only [X, Y, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => by ring
      _ ≤ X + 2 * (√X * √Y) + Y := by linarith
      _ = (√X + √Y) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]; ring
  calc √(∑ i ∈ s, p i * ‖x i + y i‖ ^ 2) ≤ √((√X + √Y) ^ 2) := Real.sqrt_le_sqrt h1
    _ = √X + √Y := Real.sqrt_sq (by positivity)

/-- Reverse triangle inequality in the weighted product space. -/
theorem abs_sqrt_weighted_sub_le {G : Type*} [SeminormedAddCommGroup G] {ι : Type*}
    (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (a b : ι → G) :
    |√(∑ i ∈ s, p i * ‖a i‖ ^ 2) - √(∑ i ∈ s, p i * ‖b i‖ ^ 2)|
      ≤ √(∑ i ∈ s, p i * ‖a i - b i‖ ^ 2) := by
  have h1 := weighted_minkowski s p hp b (fun i => a i - b i)
  have h2 := weighted_minkowski s p hp a (fun i => b i - a i)
  simp only [add_sub_cancel] at h1 h2
  have e : ∑ i ∈ s, p i * ‖b i - a i‖ ^ 2 = ∑ i ∈ s, p i * ‖a i - b i‖ ^ 2 :=
    sum_congr rfl fun i _ => by rw [norm_sub_rev]
  rw [e] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Weighted variance identity (trace of `eq:weighted_parallel_axis` at `z = 0`):
`∑ pᵢ ‖rᵢ - r̄‖² = ∑ pᵢ ‖rᵢ‖² - ‖r̄‖²` with `r̄ = ∑ pᵢ rᵢ`, `∑ pᵢ = 1`. -/
theorem weighted_var_eq {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∑ i ∈ s, p i = 1)
    (r : ι → F) :
    ∑ i ∈ s, p i * ‖r i - ∑ j ∈ s, p j • r j‖ ^ 2
      = ∑ i ∈ s, p i * ‖r i‖ ^ 2 - ‖∑ j ∈ s, p j • r j‖ ^ 2 := by
  set rb := ∑ j ∈ s, p j • r j
  have hin : ∑ i ∈ s, p i * inner ℝ (r i) rb = ‖rb‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [rb, sum_inner, inner_smul_left, RCLike.conj_to_real]
  simp only [norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp]
  have : ∑ i ∈ s, p i * (2 * inner ℝ (r i) rb) = 2 * ‖rb‖ ^ 2 := by
    rw [← hin, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this]; ring

end Weighted

section Diversity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Weighted prediction diversity `∑_{t≤T} q_{T,t} ‖f(w_t) - f̄_T‖²`. -/
def predDiv (β : ℝ) (f : E → F) (w : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * ‖f (w t) - predAvg β f w T‖ ^ 2

/-- Linearized diversity `∑_{t≤T} q_{T,t} ‖A(w_t - w̃_T)‖² = tr(A Σ_T Aᵀ)`
(`trace_comp_histCov_comp_adjoint`). -/
def linDiv (β : ℝ) (A : E →L[ℝ] F) (w : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * ‖A (w t - ema β w T)‖ ^ 2

/-- **`eq:prediction_diversity_geometry`.** Under the global Jacobian condition of
`thm:predictive_memory` (derivative `J z` within the hull of `{w_0,…,w_T}`, `J` `M`-Lipschitz on the
hull, `M ≥ 0`), with `J̃ = J(w̃_T)`:
`|√(∑ q‖f(w_t) - f̄‖²) - √(∑ q‖J̃(w_t - w̃)‖²)| ≤ √(∑ q‖f(w_t) - f̄ - J̃(w_t - w̃)‖²)
  ≤ √(∑ q‖f(w_t) - f(w̃) - J̃(w_t - w̃)‖²) ≤ M/2 · √(∑ q‖w_t - w̃‖⁴)`. -/
theorem prediction_diversity_geometry {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E)
    (T : ℕ) {f : E → F} {J : E → E →L[ℝ] F} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z ∈ convexHull ℝ (histSet w T),
      HasFDerivWithinAt f (J z) (convexHull ℝ (histSet w T)) z)
    (hJ : ∀ a ∈ convexHull ℝ (histSet w T), ∀ b ∈ convexHull ℝ (histSet w T),
      ‖J a - J b‖ ≤ M * ‖a - b‖) :
    |√(predDiv β f w T) - √(linDiv β (J (ema β w T)) w T)|
        ≤ √(∑ t ∈ range (T + 1), weight β T t
              * ‖f (w t) - predAvg β f w T - J (ema β w T) (w t - ema β w T)‖ ^ 2) ∧
      √(∑ t ∈ range (T + 1), weight β T t
              * ‖f (w t) - predAvg β f w T - J (ema β w T) (w t - ema β w T)‖ ^ 2)
        ≤ √(∑ t ∈ range (T + 1), weight β T t
              * ‖f (w t) - f (ema β w T) - J (ema β w T) (w t - ema β w T)‖ ^ 2) ∧
      √(∑ t ∈ range (T + 1), weight β T t
              * ‖f (w t) - f (ema β w T) - J (ema β w T) (w t - ema β w T)‖ ^ 2)
        ≤ M / 2 * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - ema β w T‖ ^ 4) := by
  set wt := ema β w T
  set Jt := J wt
  have hq : ∀ t ∈ range (T + 1), 0 ≤ weight β T t := fun t _ => weight_nonneg hβ0 hβ1 T t
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_sqrt_weighted_sub_le (range (T + 1)) (weight β T) hq
      (fun t => f (w t) - predAvg β f w T) (fun t => Jt (w t - wt))
    exact h
  · -- residuals `r_t = f(w_t) - f(w̃) - J̃(w_t - w̃)` have weighted mean `f̄ - f(w̃)`
    set r : ℕ → F := fun t => f (w t) - f wt - Jt (w t - wt)
    have hzero : ∑ t ∈ range (T + 1), weight β T t • (w t - wt) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, weight_sum, one_smul, wt,
        ← ema_eq_weighted, sub_self]
    have hmean : ∑ t ∈ range (T + 1), weight β T t • r t = predAvg β f w T - f wt := by
      have hJ0 : ∑ t ∈ range (T + 1), weight β T t • Jt (w t - wt) = 0 := by
        rw [← map_zero Jt, ← hzero, map_sum]; simp only [map_smul]
      simp only [r, smul_sub, sum_sub_distrib, ← sum_smul, weight_sum, one_smul, hJ0, sub_zero,
        predAvg]
    have hvar := weighted_var_eq (range (T + 1)) (weight β T) (weight_sum β T) r
    rw [hmean] at hvar
    have e : ∀ t, f (w t) - predAvg β f w T - Jt (w t - wt) = r t - (predAvg β f w T - f wt) := by
      intro t; simp only [r]; abel
    simp only [e]
    rw [hvar]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖predAvg β f w T - f wt‖])
  · have hseg : ∀ t ∈ range (T + 1), segment ℝ wt (w t) ⊆ convexHull ℝ (histSet w T) :=
      fun t ht => (convex_convexHull ℝ _).segment_subset (ema_mem_convexHull hβ0 hβ1 w T)
        (mem_convexHull_histSet w ht)
    have hterm : ∀ t ∈ range (T + 1),
        weight β T t * ‖f (w t) - f wt - Jt (w t - wt)‖ ^ 2
          ≤ (M / 2) ^ 2 * (weight β T t * ‖w t - wt‖ ^ 4) := by
      intro t ht
      have h := taylor_remainder_le hf hJ (hseg t ht)
      have h2 : ‖f (w t) - f wt - Jt (w t - wt)‖ ^ 2 ≤ (M / 2 * ‖w t - wt‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      calc _ ≤ weight β T t * (M / 2 * ‖w t - wt‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (hq t ht)
        _ = _ := by ring
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    calc _ ≤ √((M / 2) ^ 2 * ∑ t ∈ range (T + 1), weight β T t * ‖w t - wt‖ ^ 4) :=
          Real.sqrt_le_sqrt hsum
      _ = M / 2 * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - wt‖ ^ 4) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `‖w_t - w̃_T‖ ≤ D` whenever all pairwise distances of `w_0,…,w_T` are `≤ D` (`β ∈ [0,1]`). -/
lemma norm_sub_ema_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ) {D : ℝ}
    (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) {t : ℕ} (ht : t ≤ T) :
    ‖w t - ema β w T‖ ≤ D := by
  have e : w t - ema β w T = ∑ s ∈ range (T + 1), weight β T s • (w t - w s) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, weight_sum, one_smul, ← ema_eq_weighted]
  rw [e]
  calc _ ≤ ∑ s ∈ range (T + 1), ‖weight β T s • (w t - w s)‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ range (T + 1), weight β T s * D := by
        refine sum_le_sum fun s hs => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hβ0 hβ1 T s)]
        exact mul_le_mul_of_nonneg_left (hD t ht s (Nat.lt_succ_iff.mp (mem_range.mp hs)))
          (weight_nonneg hβ0 hβ1 T s)
    _ = D := by rw [← sum_mul, weight_sum, one_mul]

/-- Under `ass:bounded_domain` (`‖w_i - w_j‖ ≤ D` for `i, j ≤ T`), the last expression of
`eq:prediction_diversity_geometry` is at most `M D √(c_T/2)`. -/
theorem prediction_diversity_domain {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ)
    {M D : ℝ} (hM : 0 ≤ M) (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    M / 2 * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - ema β w T‖ ^ 4)
      ≤ M * D * √(histMin β w T / 2) := by
  have hD0 : 0 ≤ D := by have := hD 0 (Nat.zero_le _) 0 (Nat.zero_le _); simpa using this
  have hc := histMin_nonneg hβ0 hβ1 w T
  have hsum : ∑ t ∈ range (T + 1), weight β T t * ‖w t - ema β w T‖ ^ 4
      ≤ D ^ 2 * (2 * histMin β w T) := by
    have e : D ^ 2 * (2 * histMin β w T)
        = ∑ t ∈ range (T + 1), D ^ 2 * (weight β T t * ‖w t - ema β w T‖ ^ 2) := by
      rw [histMin_eq, ← mul_sum]; ring
    rw [e]
    refine sum_le_sum fun t ht => ?_
    have hn := norm_sub_ema_le hβ0 hβ1 w T hD (Nat.lt_succ_iff.mp (mem_range.mp ht))
    have h0 := norm_nonneg (w t - ema β w T)
    have hq := weight_nonneg hβ0 hβ1 T t
    have : ‖w t - ema β w T‖ ^ 4 ≤ D ^ 2 * ‖w t - ema β w T‖ ^ 2 := by
      have := pow_le_pow_left₀ h0 hn 2
      nlinarith [sq_nonneg ‖w t - ema β w T‖]
    nlinarith
  calc M / 2 * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - ema β w T‖ ^ 4)
      ≤ M / 2 * √(D ^ 2 * (2 * histMin β w T)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by positivity)
    _ = M * D * √(histMin β w T / 2) := by
        have e : D ^ 2 * (2 * histMin β w T) = (2 * D) ^ 2 * (histMin β w T / 2) := by ring
        rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring

/-- Affine predictors `f(z) = A z + b`: actual and linearized diversities coincide. -/
theorem affine_diversity_eq (β : ℝ) (w : ℕ → E) (T : ℕ) (A : E →L[ℝ] F) (b : F) :
    predDiv β (fun z => A z + b) w T = linDiv β A w T := by
  unfold predDiv linDiv
  rw [predictive_memory_affine]
  refine sum_congr rfl fun t _ => ?_
  rw [add_sub_add_right_eq_sub, ← map_sub]

/-- `A ∘ (x yᵀ) ∘ Aᵀ = (Ax)(Ay)ᵀ`. -/
lemma comp_rankOne_comp_adjoint [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) (x y : E) :
    A ∘L InnerProductSpace.rankOne ℝ x y ∘L ContinuousLinearMap.adjoint A
      = InnerProductSpace.rankOne ℝ (A x) (A y) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_right]

lemma comp_sum_comp {ι : Type*} (s : Finset ι) (A : E →L[ℝ] F) (S : ι → E →L[ℝ] E)
    (B : F →L[ℝ] E) : A ∘L (∑ i ∈ s, S i) ∘L B = ∑ i ∈ s, A ∘L S i ∘L B := by
  ext v; simp [map_sum]

lemma comp_smul_comp (c : ℝ) (A : E →L[ℝ] F) (S : E →L[ℝ] E) (B : F →L[ℝ] E) :
    A ∘L (c • S) ∘L B = c • (A ∘L S ∘L B) := by
  ext v; simp

/-- `tr(A Σ_T Aᵀ) = ∑_{t≤T} q_{T,t} ‖A(w_t - w̃_T)‖²` (finite-dimensional `E`, `F`). -/
theorem trace_comp_histCov_comp_adjoint [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (β : ℝ) (A : E →L[ℝ] F) (w : ℕ → E) (T : ℕ) :
    LinearMap.trace ℝ F
        ((A ∘L histCov β w T ∘L ContinuousLinearMap.adjoint A : F →L[ℝ] F) : F →ₗ[ℝ] F)
      = linDiv β A w T := by
  unfold histCov linDiv
  rw [comp_sum_comp, ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [comp_smul_comp, ContinuousLinearMap.toLinearMap_smul, map_smul, outer,
    comp_rankOne_comp_adjoint, InnerProductSpace.trace_rankOne, real_inner_self_eq_norm_sq,
    smul_eq_mul]

/-- Kernel form of the affine diversity (`eq:geometry_kernel`):
`∑ q_{T,t} ‖A(w_t - w̃_T)‖² = ∑_{i,j<T} α_iα_j (K_T)_{ij} ⟪A u_i, A u_j⟫`
(`= tr(A U_T K_T U_Tᵀ Aᵀ) = ‖A U_T K_T^{1/2}‖_F²`), online trajectory, `β ≠ 0`. -/
theorem affine_diversity_kernel [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {β : ℝ}
    (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (A : E →L[ℝ] F) :
    linDiv β A (online w₀ α u) T
      = ∑ i ∈ range T, ∑ j ∈ range T,
          α i * α j * histKernel β T i j * inner ℝ (A (u i)) (A (u j)) := by
  rw [← trace_comp_histCov_comp_adjoint, geometry_kernel hβ, kernelOp, comp_sum_comp,
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [comp_sum_comp, ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [comp_smul_comp, ContinuousLinearMap.toLinearMap_smul, map_smul, comp_rankOne_comp_adjoint,
    InnerProductSpace.trace_rankOne, smul_eq_mul, real_inner_comm]

end Diversity

end

end EMA
