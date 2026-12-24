/-
`lem:temporal_correlation_kernel` (appendix E) for general schedules `β : ℕ → ℝ`.

* `chiLim β_inf r = (1 - β_inf)(1 + β_inf r) / ((1 + β_inf)(1 - β_inf r))` (`eq:memory_variance_ratio`).
* `chiT_nonneg` : `0 ≤ χ_T(r)`.
* `chiT_le_one_sub_weight_zero_sq` : `χ_T(r) ≤ (1 - q_{T,0})²`.
* `chiT_le_weightSqMass_mul` : `χ_T(r) ≤ q_T^{(2)} (1 + r) / (1 - r)` for `r ∈ [0, 1)`.
* `chiStar_split` : `χ*_T(r) = q_{T,0}² + 2 q_{T,0} (ρ_T(r) - q_{T,0}) + χ_T(r)`.
-/
import EMA.Generalization.Defs

namespace EMA

open Finset

noncomputable section

/-- Closed-form candidate for the limiting correlation kernel `χ_∞(r) = (1 - β_inf)(1 + β_inf r) / ((1 + β_inf)(1 - β_inf r))`
(`eq:memory_variance_ratio`). The convergence assertion (E.22) is separate. -/
def chiLim (β_inf r : ℝ) : ℝ := (1 - β_inf) * (1 + β_inf * r) / ((1 + β_inf) * (1 - β_inf * r))

lemma chiLim_le_one {β_inf r : ℝ} (hβ0 : 0 < β_inf) (hβ1 : β_inf < 1) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    chiLim β_inf r ≤ 1 := by
  unfold chiLim
  have h1 : 0 < 1 + β_inf := by linarith
  have h2 : 0 < 1 - β_inf * r := by nlinarith
  rw [div_le_one (mul_pos h1 h2)]
  nlinarith

lemma sum_weight_Icc_one (β : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, weight β T t = 1 - weight β T 0 := by
  have h := weight_sum β T
  rw [sum_range_succ', ← sum_Icc_one_eq_sum_range] at h
  linarith

lemma chiT_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (T : ℕ) : 0 ≤ chiT β r T :=
  sum_nonneg fun s _ => sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (weight_nonneg hβ0 hβ1 T s) (weight_nonneg hβ0 hβ1 T t))
      (pow_nonneg hr0 _)

/-- `χ_T(r) ≤ (1 - q_{T,0})²` for `β_t ∈ [0, 1]` and `r ∈ [0, 1]`. -/
theorem chiT_le_one_sub_weight_zero_sq {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) :
    chiT β r T ≤ (1 - weight β T 0) ^ 2 := by
  calc chiT β r T
      ≤ ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T, weight β T s * weight β T t := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        have hw : 0 ≤ weight β T s * weight β T t :=
          mul_nonneg (weight_nonneg hβ0 hβ1 T s) (weight_nonneg hβ0 hβ1 T t)
        exact mul_le_of_le_one_right hw (pow_le_one₀ hr0 hr1)
    _ = (∑ t ∈ Icc 1 T, weight β T t) ^ 2 := by
        rw [sq, sum_mul_sum]
    _ = (1 - weight β T 0) ^ 2 := by
        rw [sum_weight_Icc_one]

/-- Helper: for any `s ∈ Icc 1 T` and `r ∈ [0, 1)`, `∑_{t=1}^T r^{|s-t|} ≤ (1 + r) / (1 - r)`. -/
private lemma row_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {T s : ℕ}
    (hs1 : 1 ≤ s) (hsT : s ≤ T) :
    ∑ t ∈ Icc 1 T, r ^ (Int.natAbs ((s : ℤ) - t)) ≤ (1 + r) / (1 - r) := by
  have hunion : Icc 1 T = Icc 1 s ∪ Icc (s + 1) T := by
    ext t; simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 s) (Icc (s + 1) T) :=
    Finset.disjoint_left.mpr fun t h1 h2 => by simp only [mem_Icc] at h1 h2; omega
  rw [hunion, sum_union hdisj]
  have hleft : ∑ t ∈ Icc 1 s, r ^ (Int.natAbs ((s : ℤ) - t)) = ∑ k ∈ range s, r ^ k := by
    refine sum_bij (fun t _ => s - t) (fun t ht => ?_) (fun a ha b hb h => ?_)
      (fun k hk => ⟨s - k, ?_, by simp only [mem_range] at hk; omega⟩) (fun t ht => ?_)
    · simp only [mem_Icc, mem_range] at ht ⊢; omega
    · simp only [mem_Icc] at ha hb; omega
    · simp only [mem_range, mem_Icc] at hk ⊢; omega
    · simp only [mem_Icc] at ht
      congr 1; omega
  have hright : ∑ t ∈ Icc (s + 1) T, r ^ (Int.natAbs ((s : ℤ) - t))
      = r * ∑ k ∈ range (T - s), r ^ k := by
    rw [mul_sum]
    refine sum_bij (fun t _ => t - (s + 1)) (fun t ht => ?_) (fun a ha b hb h => ?_)
      (fun k hk => ⟨s + 1 + k, ?_, by omega⟩) (fun t ht => ?_)
    · simp only [mem_Icc, mem_range] at ht ⊢; omega
    · simp only [mem_Icc] at ha hb; omega
    · simp only [mem_range, mem_Icc] at hk ⊢; omega
    · simp only [mem_Icc] at ht
      rw [show Int.natAbs ((s : ℤ) - t) = (t - (s + 1)) + 1 by omega, pow_succ']
  rw [hleft, hright]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hL : ∑ k ∈ range s, r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1r, mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hr0 s]
  have hR : ∑ k ∈ range (T - s), r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1r, mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hr0 (T - s)]
  have hR' : r * ∑ k ∈ range (T - s), r ^ k ≤ r * (1 / (1 - r)) :=
    mul_le_mul_of_nonneg_left hR hr0
  have hcomb : 1 / (1 - r) + r * (1 / (1 - r)) = (1 + r) / (1 - r) := by ring
  linarith

/-- `χ_T(r) ≤ q_T^{(2)} (1 + r) / (1 - r)` for `r ∈ [0, 1)` (`lem:temporal_correlation_kernel`). -/
theorem chiT_le_weightSqMass_mul (β : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    chiT β r T ≤ weightSqMass β T * ((1 + r) / (1 - r)) := by
  have hsym : ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
      weight β T t ^ 2 * r ^ (Int.natAbs ((s : ℤ) - t))
      = ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
        weight β T s ^ 2 * r ^ (Int.natAbs ((s : ℤ) - t)) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [show Int.natAbs ((t : ℤ) - s) = Int.natAbs ((s : ℤ) - t) by
      rw [show (t : ℤ) - s = -((s : ℤ) - t) by ring, Int.natAbs_neg]]
  have hstep1 : chiT β r T
      ≤ ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
        weight β T s ^ 2 * r ^ (Int.natAbs ((s : ℤ) - t)) := by
    have h2 : 2 * chiT β r T
        ≤ ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
          (weight β T s ^ 2 * r ^ (Int.natAbs ((s : ℤ) - t))
            + weight β T t ^ 2 * r ^ (Int.natAbs ((s : ℤ) - t))) := by
      unfold chiT
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      have hsq : 0 ≤ (weight β T s - weight β T t) ^ 2 := sq_nonneg _
      have hrp : 0 ≤ r ^ (Int.natAbs ((s : ℤ) - t)) := pow_nonneg hr0 _
      nlinarith
    simp_rw [sum_add_distrib] at h2
    rw [hsym] at h2
    linarith
  refine hstep1.trans ?_
  unfold weightSqMass
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (row_geom_sum_le hr0 hr1 (mem_Icc.mp hs).1 (mem_Icc.mp hs).2) (sq_nonneg _)

/-- Split of `χ*_T(r)` separating time zero from `{1, …, T}`. -/
theorem chiStar_split (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    chiStar β r T
      = weight β T 0 ^ 2 + 2 * weight β T 0 * (rhoT β r T - weight β T 0) + chiT β r T := by
  set F : ℕ → ℕ → ℝ := fun i j =>
    weight β T i * weight β T j * r ^ (Int.natAbs ((i : ℤ) - j)) with hF
  have hstar : chiStar β r T = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), F i j := rfl
  have hw : chiT β r T = ∑ i ∈ range T, ∑ j ∈ range T, F (i + 1) (j + 1) := by
    unfold chiT
    rw [sum_Icc_one_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_Icc_one_eq_sum_range]
  have hsplit : (∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), F i j)
      = F 0 0 + ∑ i ∈ range T, F (i + 1) 0 + ∑ j ∈ range T, F 0 (j + 1)
        + ∑ i ∈ range T, ∑ j ∈ range T, F (i + 1) (j + 1) := by
    rw [sum_range_succ']
    simp_rw [sum_range_succ' (F _)]
    rw [sum_add_distrib]
    ring
  have hrho : rhoT β r T - weight β T 0 = ∑ i ∈ range T, weight β T (i + 1) * r ^ (i + 1) := by
    unfold rhoT
    rw [sum_range_succ', pow_zero, mul_one]
    ring
  rw [hstar, hsplit, hw, hrho]
  have e0 : F 0 0 = weight β T 0 ^ 2 := by simp [hF, pow_two]
  have e1 : ∑ i ∈ range T, F (i + 1) 0
      = weight β T 0 * ∑ i ∈ range T, weight β T (i + 1) * r ^ (i + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hF]
    rw [show Int.natAbs (((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = i + 1 by omega]
    ring
  have e2 : ∑ j ∈ range T, F 0 (j + 1)
      = weight β T 0 * ∑ j ∈ range T, weight β T (j + 1) * r ^ (j + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hF]
    rw [show Int.natAbs (((0 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) = j + 1 by omega]
    ring
  rw [e0, e1, e2]
  ring

end

end EMA
