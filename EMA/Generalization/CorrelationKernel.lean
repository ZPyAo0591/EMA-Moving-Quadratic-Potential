/-
Deterministic kernel identities used by `thm:correlation_stability` (appendix E) and
`thm:correlated_predictive_benefit` (appendix D). These are material claims, not inventory results.

* `weighted_chiT` : `∑_{s,t=1}^T q_{T,s} q_{T,t} r^{|s-t|} = χ_T(β,r)`, the step that is marked
  `eq:finite_memory_variance` in the proof of `thm:correlation_stability`.
* `chiStar_eq` : the first line of `eq:stationary_history_factor`,
  `χ*_T = β^{2T} + 2β^T(1-β)∑_{t=1}^T β^{T-t} r^t + χ_T`.
* `chiStar_tendsto` : its second line, `χ*_T → (1-β)(1+βr)/((1+β)(1-βr))` (`0<β<1`, `r∈[0,1]`).
-/
import EMA.Generalization.TemporalKernel

namespace EMA

open Finset Filter Topology

noncomputable section

private lemma sum_Icc_one_eq_sum_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ) :
    ∑ t ∈ Icc 1 T, f t = ∑ t ∈ range T, f (t + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- `∑_{t=1}^T f(t) = ∑_{j<T} f(T-j)`. -/
private lemma sum_Icc_one_eq_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ) :
    ∑ t ∈ Icc 1 T, f t = ∑ j ∈ range T, f (T - j) := by
  rw [sum_Icc_one_eq_sum_range', ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [show T - 1 - j + 1 = T - j by have := mem_range.mp hj; omega]

/-- `∑_{s,t=1}^T q_{T,s} q_{T,t} r^{|s-t|} = χ_T(β,r)` (any real `β`, `r`, every `T`). -/
theorem weighted_chiT (β r : ℝ) (T : ℕ) :
    ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
        weight β T s * weight β T t * r ^ (Int.natAbs ((s : ℤ) - t)) = chiT β r T := by
  rw [sum_Icc_one_eq_reflect]
  simp_rw [sum_Icc_one_eq_reflect (fun t => weight β T _ * weight β T t * r ^ (Int.natAbs ((_ : ℤ) - t)))]
  unfold chiT
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [weight_of_pos (by omega : T - i ≠ 0), weight_of_pos (by omega : T - j ≠ 0),
    show T - (T - i) = i by omega, show T - (T - j) = j by omega,
    show Int.natAbs (((T - i : ℕ) : ℤ) - ((T - j : ℕ) : ℤ)) = Int.natAbs ((i : ℤ) - j) by omega,
    pow_add]
  ring

/-- Splitting a double sum over `{0..T}²` into the corner, the two borders and the interior. -/
private lemma double_sum_split (F : ℕ → ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), F i j
      = F 0 0 + ∑ i ∈ range T, F (i + 1) 0 + ∑ j ∈ range T, F 0 (j + 1)
        + ∑ i ∈ range T, ∑ j ∈ range T, F (i + 1) (j + 1) := by
  rw [sum_range_succ']
  simp_rw [sum_range_succ' (F _)]
  rw [sum_add_distrib]
  ring

/-- First line of `eq:stationary_history_factor`:
`χ*_T = β^{2T} + 2β^T(1-β)∑_{t=1}^T β^{T-t} r^t + χ_T` (any real `β`, `r`, every `T`). -/
theorem chiStar_eq (β r : ℝ) (T : ℕ) :
    chiStar β r T = β ^ (2 * T) + 2 * β ^ T * (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t
      + chiT β r T := by
  set F : ℕ → ℕ → ℝ := fun i j => weight β T i * weight β T j * r ^ (Int.natAbs ((i : ℤ) - j))
    with hF
  have hstar : chiStar β r T = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), F i j := rfl
  have hw : ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
      weight β T s * weight β T t * r ^ (Int.natAbs ((s : ℤ) - t))
        = ∑ i ∈ range T, ∑ j ∈ range T, F (i + 1) (j + 1) := by
    rw [sum_Icc_one_eq_sum_range']
    refine sum_congr rfl fun i _ => ?_
    rw [sum_Icc_one_eq_sum_range']
  rw [← weighted_chiT, hw, hstar, double_sum_split]
  have e0 : F 0 0 = β ^ (2 * T) := by
    simp only [hF, weight_zero_right, sub_self, Int.natAbs_zero, pow_zero, mul_one, ← pow_add]
    ring_nf
  have e1 : ∑ i ∈ range T, F (i + 1) 0
      = β ^ T * (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t := by
    rw [sum_Icc_one_eq_sum_range', mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hF, weight_zero_right, weight_of_pos (Nat.succ_ne_zero i)]
    rw [show Int.natAbs (((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = i + 1 by omega]
    ring
  have e2 : ∑ j ∈ range T, F 0 (j + 1)
      = β ^ T * (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t := by
    rw [sum_Icc_one_eq_sum_range', mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hF, weight_zero_right, weight_of_pos (Nat.succ_ne_zero j)]
    rw [show Int.natAbs (((0 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) = j + 1 by omega]
    ring
  rw [e0, e1, e2]
  ring

/-- Second line of `eq:stationary_history_factor`: `χ*_T → χ(β,r)` for `0 < β < 1`, `r ∈ [0,1]`. -/
theorem chiStar_tendsto {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (chiStar β r) atTop (𝓝 (chiLim β r)) := by
  have hpow2 : Tendsto (fun T : ℕ => β ^ (2 * T)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
  have hpow : Tendsto (fun T : ℕ => β ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  -- the cross term is between `0` and `2β^T`
  have hcross : Tendsto (fun T : ℕ => 2 * β ^ T * (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun T => ?_) (fun T => ?_) (by simpa using hpow.const_mul 2)
    · have : 0 ≤ 1 - β := by linarith
      exact mul_nonneg (by positivity) (sum_nonneg fun t _ => by positivity)
    · have hs : (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t ≤ 1 := by
        calc (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t
            ≤ (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by linarith)
              exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0 hr1)
          _ = (1 - β) * ∑ j ∈ range T, β ^ j := by
              rw [sum_Icc_one_eq_reflect]
              congr 1
              refine sum_congr rfl fun j hj => ?_
              rw [show T - (T - j) = j by have := mem_range.mp hj; omega]
          _ = 1 - β ^ T := mul_neg_geom_sum β T
          _ ≤ 1 := by linarith [pow_nonneg hβ0.le T]
      have hb : 0 ≤ 2 * β ^ T := by positivity
      calc 2 * β ^ T * (1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t
          = 2 * β ^ T * ((1 - β) * ∑ t ∈ Icc 1 T, β ^ (T - t) * r ^ t) := by ring
        _ ≤ 2 * β ^ T * 1 := mul_le_mul_of_nonneg_left hs hb
        _ = 2 * β ^ T := mul_one _
  have h := (hpow2.add hcross).add (chiT_tendsto hβ0 hβ1 hr0 hr1)
  rw [zero_add, zero_add] at h
  exact h.congr fun T => (chiStar_eq β r T).symm

end

end EMA
