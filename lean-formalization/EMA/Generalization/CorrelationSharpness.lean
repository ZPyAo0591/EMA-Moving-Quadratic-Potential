/-
Sharpness of both moment bounds of `thm:correlation_stability` ("Both moment bounds are sharp").

The witness is the paper's construction: on the Gaussian product space `gaussProd T`, with
`𝒢 = ⊥` (so `E[·|𝒢]` is the expectation), `X_0 = 0` and, for `t ≥ 1`,
`X_t = (c + Y_t) e` with `‖e‖ = 1`, where `Y` is the AR(1) recursion
`Y_1 = √V ε_1`, `Y_{t+1} = r Y_t + √((1-r²)V) ε_{t+1}`, `ε_k` i.i.d. `N(0,1)`.
Then `E[X_t|𝒢] = c e` (constant aligned conditional mean) and
`E⟪X_s - E[X_s|𝒢], X_t - E[X_t|𝒢]⟫ = V r^{|s-t|}` exactly.

* `arCoef`, `arCov_eq` : AR(1) coefficients and `∑_k a_{s,k} a_{t,k} = V r^{|s-t|}`.
* `retained_conditional_moment_sharp` : equality in `eq:retained_conditional_moment`.
* `correlation_stability_sharp` : equality in `eq:correlation_stability`.
-/
import EMA.Generalization.CorrelationStability
import EMA.Auxiliary.GaussianModel

set_option linter.deprecated false

namespace EMA

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- AR(1) coefficients: `Y_t = ∑_k arCoef V r t k ε_k` (innovation `ε_k` enters at time `k`). -/
def arCoef (V r : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 1 then √V else 0
  | t + 2, k => r * arCoef V r (t + 1) k + if k = t + 2 then √((1 - r ^ 2) * V) else 0

lemma arCoef_succ (V r : ℝ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    arCoef V r (t + 1) k = r * arCoef V r t k + if k = t + 1 then √((1 - r ^ 2) * V) else 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rfl

lemma arCoef_eq_zero_of_lt (V r : ℝ) : ∀ {t k : ℕ}, t < k → arCoef V r t k = 0
  | 0, _, _ => rfl
  | 1, k, h => by
      simp only [arCoef]
      rw [if_neg (by omega)]
  | t + 2, k, h => by
      simp only [arCoef]
      rw [arCoef_eq_zero_of_lt V r (by omega : t + 1 < k), if_neg (by omega)]
      ring

/-- `∑_{k<T} a_{s,k+1} a_{t,k+1}`, the covariance of `Y_s` and `Y_t`. -/
def arCov (V r : ℝ) (T s t : ℕ) : ℝ :=
  ∑ k ∈ range T, arCoef V r s (k + 1) * arCoef V r t (k + 1)

lemma arCov_comm (V r : ℝ) (T s t : ℕ) : arCov V r T s t = arCov V r T t s := by
  unfold arCov
  exact sum_congr rfl fun k _ => mul_comm _ _

lemma arCov_diag {V r : ℝ} (hV : 0 ≤ V) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {T : ℕ} :
    ∀ t, 1 ≤ t → t ≤ T → arCov V r T t t = V := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htT
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have hterm : ∀ k, arCoef V r 1 (k + 1) * arCoef V r 1 (k + 1) = if k = 0 then V else 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp [arCoef, Real.mul_self_sqrt hV]
        · simp [arCoef, hk]
      unfold arCov
      simp only [zero_add, hterm, sum_ite_eq', mem_range]
      rw [if_pos (by omega)]
    · have hc : √((1 - r ^ 2) * V) * √((1 - r ^ 2) * V) = (1 - r ^ 2) * V :=
        Real.mul_self_sqrt (mul_nonneg (by nlinarith) hV)
      have hterm : ∀ k, arCoef V r (t + 1) (k + 1) * arCoef V r (t + 1) (k + 1)
          = r ^ 2 * (arCoef V r t (k + 1) * arCoef V r t (k + 1))
            + if k = t then (1 - r ^ 2) * V else 0 := by
        intro k
        rw [arCoef_succ V r hpos]
        by_cases hk : k = t
        · subst hk
          rw [arCoef_eq_zero_of_lt V r (by omega : k < k + 1)]
          simp [hc]
        · simp only [show ¬(k + 1 = t + 1) by omega, if_false, if_neg hk]
          ring
      unfold arCov
      simp only [hterm, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_range]
      have := ih hpos (by omega)
      unfold arCov at this
      rw [this, if_pos (by omega)]
      ring

lemma arCov_shift {V r : ℝ} (hV : 0 ≤ V) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {T : ℕ} (s : ℕ)
    (hs : 1 ≤ s) : ∀ j, s + j ≤ T → arCov V r T s (s + j) = r ^ j * V := by
  intro j
  induction j with
  | zero => intro h; simpa using arCov_diag hV hr0 hr1 s hs h
  | succ j ih =>
    intro hj
    have hterm : ∀ k, arCoef V r s (k + 1) * arCoef V r (s + j + 1) (k + 1)
        = r * (arCoef V r s (k + 1) * arCoef V r (s + j) (k + 1)) := by
      intro k
      rw [arCoef_succ V r (by omega : 1 ≤ s + j)]
      by_cases hk : k = s + j
      · subst hk
        rw [arCoef_eq_zero_of_lt V r (by omega : s < s + j + 1)]
        ring
      · simp only [show ¬(k + 1 = s + j + 1) by omega, if_false]
        ring
    unfold arCov
    rw [show s + (j + 1) = s + j + 1 by ring]
    simp only [hterm, ← mul_sum]
    have := ih (by omega)
    unfold arCov at this
    rw [this]
    ring

/-- `∑_k a_{s,k} a_{t,k} = V r^{|s-t|}` for `1 ≤ s, t ≤ T`. -/
lemma arCov_eq {V r : ℝ} (hV : 0 ≤ V) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {T s t : ℕ} (hs : 1 ≤ s)
    (hsT : s ≤ T) (ht : 1 ≤ t) (htT : t ≤ T) :
    arCov V r T s t = V * r ^ (Int.natAbs ((s : ℤ) - t)) := by
  rcases le_total s t with hst | hts
  · obtain ⟨j, rfl⟩ : ∃ j, t = s + j := ⟨t - s, by omega⟩
    rw [arCov_shift hV hr0 hr1 s hs j htT, show Int.natAbs ((s : ℤ) - ((s + j : ℕ) : ℤ)) = j by
      omega]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, s = t + j := ⟨s - t, by omega⟩
    rw [arCov_comm, arCov_shift hV hr0 hr1 t ht j hsT,
      show Int.natAbs (((t + j : ℕ) : ℤ) - (t : ℤ)) = j by omega]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The scalar AR(1) process on the Gaussian space. -/
def arY (V r : ℝ) (T t : ℕ) (ω : Fin T → ℝ) : ℝ :=
  gLin (fun k : Fin T => arCoef V r t (k + 1)) ω

/-- The witness process `X_0 = 0`, `X_t = (c + Y_t) e` for `t ≥ 1`. -/
def arX (e : E) (c V r : ℝ) (T t : ℕ) (ω : Fin T → ℝ) : E :=
  if t = 0 then 0 else (c + arY V r T t ω) • e

lemma integral_arY_mul (V r : ℝ) (T s t : ℕ) :
    ∫ ω, arY V r T s ω * arY V r T t ω ∂gaussProd T = arCov V r T s t := by
  unfold arY arCov
  rw [integral_gLin_mul]
  exact Fin.sum_univ_eq_sum_range (fun k => arCoef V r s (k + 1) * arCoef V r t (k + 1)) T

omit [CompleteSpace E] in
lemma memLp_arX (e : E) (c V r : ℝ) (T t : ℕ) : MemLp (arX e c V r T t) 2 (gaussProd T) := by
  unfold arX
  split_ifs
  · exact MemLp.zero
  · have hf : MemLp (fun ω => c + arY V r T t ω) 2 (gaussProd T) :=
      (memLp_const c).add (memLp_gLin _ 2 (by simp))
    refine hf.of_le_mul (c := ‖e‖) (hf.aestronglyMeasurable.smul_const e) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_smul, mul_comm]

lemma integral_arX (e : E) (c V r : ℝ) (T t : ℕ) :
    ∫ ω, arX e c V r T t ω ∂gaussProd T = if t = 0 then 0 else c • e := by
  unfold arX
  split_ifs
  · simp
  · have hY : Integrable (arY V r T t) (gaussProd T) := (memLp_gLin _ 1 (by simp)).integrable le_rfl
    have hY0 : ∫ ω, arY V r T t ω ∂gaussProd T = 0 := integral_gLin _
    rw [integral_smul_const, integral_add (integrable_const c) hY, hY0]
    simp

lemma condExp_arX (e : E) (c V r : ℝ) (T t : ℕ) :
    (gaussProd T)[arX e c V r T t | ⊥] = fun _ => if t = 0 then 0 else c • e := by
  rw [condExp_bot, integral_arX]

lemma cov_arX {e : E} (he : ‖e‖ = 1) (c V r : ℝ) (T : ℕ) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∫ ω, ⟪arX e c V r T s ω - (gaussProd T)[arX e c V r T s | ⊥] ω,
        arX e c V r T t ω - (gaussProd T)[arX e c V r T t | ⊥] ω⟫ ∂gaussProd T
      = arCov V r T s t := by
  rw [condExp_arX, condExp_arX, ← integral_arY_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [arX, if_neg (show s ≠ 0 by omega), if_neg (show t ≠ 0 by omega)]
  rw [← sub_smul, ← sub_smul, add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- Sharpness of `eq:retained_conditional_moment`: for every unit vector `e`, every `β`,
`v ≥ 0`, `0 ≤ r < 1`, `T` and every constant conditional mean level `c`, the witness
`X = arX e c v r T` on `gaussProd T` with `𝒢 = ⊥` and `y = 0` satisfies all hypotheses of
`retained_conditional_moment` (the covariance bound holds with equality) and attains equality. -/
theorem retained_conditional_moment_sharp {e : E} (he : ‖e‖ = 1) (β : ℝ) {v r : ℝ} (hv : 0 ≤ v)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) (c : ℝ) :
    (∀ t ≤ T, MemLp (arX e c v r T t) 2 (gaussProd T)) ∧
    arX e c v r T 0 =ᵐ[gaussProd T] (gaussProd T)[arX e c v r T 0 | ⊥] ∧
    (∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪arX e c v r T s ω - (gaussProd T)[arX e c v r T s | ⊥] ω,
          arX e c v r T t ω - (gaussProd T)[arX e c v r T t | ⊥] ω⟫ ∂gaussProd T|
        = v * r ^ (Int.natAbs ((s : ℤ) - t))) ∧
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • arX e c v r T t ω - 0‖ ^ 2 ∂gaussProd T
      = ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • (gaussProd T)[arX e c v r T t | ⊥] ω - 0‖ ^ 2
          ∂gaussProd T + v * chiT β r T := by
  have hcov : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      ∫ ω, ⟪arX e c v r T s ω - (gaussProd T)[arX e c v r T s | ⊥] ω,
          arX e c v r T t ω - (gaussProd T)[arX e c v r T t | ⊥] ω⟫ ∂gaussProd T
        = v * r ^ (Int.natAbs ((s : ℤ) - t)) := by
    intro s t hs hsT ht htT
    rw [cov_arX he c v r T hs ht, arCov_eq hv hr0 hr1.le hs hsT ht htT]
  have hX0 : arX e c v r T 0 =ᵐ[gaussProd T] (gaussProd T)[arX e c v r T 0 | ⊥] := by
    rw [condExp_arX]
    exact Filter.Eventually.of_forall fun ω => by simp [arX]
  refine ⟨fun t _ => memLp_arX e c v r T t, hX0, fun s t hs hsT ht htT => ?_, ?_⟩
  · rw [hcov s t hs hsT ht htT, abs_of_nonneg (mul_nonneg hv (pow_nonneg hr0 _))]
  · exact retained_conditional_moment_eq bot_le β v r T (fun t _ => memLp_arX e c v r T t) hX0
      hcov MemLp.zero stronglyMeasurable_const

/-- Sharpness of `eq:correlation_stability`: for every unit vector `e`, `0 ≤ β ≤ 1`, `v ≥ 0`,
`0 ≤ r < 1`, `ζ ≥ 0`, `N > 0` and `T`, the witness `X = arX e (ζ/N) (v/N) r T` on
`gaussProd T` with `𝒢 = ⊥` satisfies all hypotheses of `correlation_stability_bound` and
`E‖∑_t q_{T,t} X_t‖² = ζ²/N² (1-β^T)² + (v/N) χ_T(β,r)`. -/
theorem correlation_stability_sharp {e : E} (he : ‖e‖ = 1) {β : ℝ} {v r ζ N : ℝ} (hv : 0 ≤ v)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hζ : 0 ≤ ζ) (hN : 0 < N) (T : ℕ) :
    (∀ t ≤ T, MemLp (arX e (ζ / N) (v / N) r T t) 2 (gaussProd T)) ∧
    arX e (ζ / N) (v / N) r T 0 =ᵐ[gaussProd T] 0 ∧
    (∀ t, 1 ≤ t → t ≤ T →
      √(∫ ω, ‖(gaussProd T)[arX e (ζ / N) (v / N) r T t | ⊥] ω‖ ^ 2 ∂gaussProd T) ≤ ζ / N) ∧
    (∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪arX e (ζ / N) (v / N) r T s ω - (gaussProd T)[arX e (ζ / N) (v / N) r T s | ⊥] ω,
          arX e (ζ / N) (v / N) r T t ω
            - (gaussProd T)[arX e (ζ / N) (v / N) r T t | ⊥] ω⟫ ∂gaussProd T|
        = v * r ^ (Int.natAbs ((s : ℤ) - t)) / N) ∧
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • arX e (ζ / N) (v / N) r T t ω‖ ^ 2 ∂gaussProd T
      = ζ ^ 2 / N ^ 2 * (1 - β ^ T) ^ 2 + v / N * chiT β r T := by
  have hvN : 0 ≤ v / N := div_nonneg hv hN.le
  obtain ⟨hmem, hX0, hcov, heq⟩ := retained_conditional_moment_sharp he β hvN hr0 hr1 T (ζ / N)
  refine ⟨hmem, Filter.Eventually.of_forall fun ω => by simp [arX], fun t ht _ => ?_,
    fun s t hs hsT ht htT => ?_, ?_⟩
  · rw [condExp_arX, if_neg (by omega)]
    simp only [norm_smul, he, mul_one, Real.norm_eq_abs, integral_const, probReal_univ,
      one_smul, sq_abs]
    rw [Real.sqrt_sq (div_nonneg hζ hN.le)]
  · rw [hcov s t hs hsT ht htT]
    ring
  · simp only [sub_zero] at heq
    rw [heq]
    simp only [condExp_arX]
    congr 1
    have hsum : ∑ t ∈ range (T + 1), weight β T t • (if t = 0 then (0 : E) else (ζ / N) • e)
        = ((ζ / N) * (1 - β ^ T)) • e := by
      rw [sum_range_succ', if_pos rfl, smul_zero, add_zero, ← sum_weight_succ, mul_sum, sum_smul]
      refine sum_congr rfl fun t _ => ?_
      rw [if_neg (Nat.succ_ne_zero t), smul_smul, mul_comm]
    simp only [hsum, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, integral_const,
      probReal_univ, one_smul]
    ring

end

end EMA
