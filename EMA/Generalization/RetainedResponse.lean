/-
`lem:retained_scalar_response` (appendix E).

Let `z_t, k_t, r_t ≥ 0`, `z_0 = 0` and `z_{t+1} ≤ r_t z_t + k_t`. Then
`∑_{t=0}^T q_{T,t} z_t ≤ ∑_{s=0}^{T-1} k_s ∑_{t=s+1}^T q_{T,t} ∏_{j=s+1}^{t-1} r_j`
(`eq:retained_scalar_response`). The intermediate bound
`z_t ≤ ∑_{s=0}^{t-1} k_s ∏_{j=s+1}^{t-1} r_j` is `eq:scalar_response`.

Index sets: `∑_{s=0}^{t-1}` is `range t`; `∑_{t=s+1}^T` is `Ioc s T`; `∏_{j=s+1}^{t-1}` is
`Ioo s t` (empty, hence `1`, when `t = s + 1`).
-/
import EMA.Foundations.Weights

namespace EMA

open Finset

noncomputable section

/-- `eq:scalar_response`. Only `r_t ≥ 0`, `z_0 = 0` and the recursion are used. -/
theorem scalar_response (z k r : ℕ → ℝ) (hr : ∀ t, 0 ≤ r t) (hz0 : z 0 = 0)
    (hrec : ∀ t, z (t + 1) ≤ r t * z t + k t) (t : ℕ) :
    z t ≤ ∑ s ∈ range t, k s * ∏ j ∈ Ioo s t, r j := by
  induction t with
  | zero => simp [hz0]
  | succ t ih =>
    have hstep : ∑ s ∈ range (t + 1), k s * ∏ j ∈ Ioo s (t + 1), r j
        = r t * ∑ s ∈ range t, k s * ∏ j ∈ Ioo s t, r j + k t := by
      rw [sum_range_succ, mul_sum]
      congr 1
      · refine sum_congr rfl fun s hs => ?_
        have hst : s < t := mem_range.mp hs
        rw [Finset.Ioo_add_one_right_eq_Ioc, ← Finset.insert_right_Ioo hst,
          prod_insert (by simp)]
        ring
      · rw [Finset.Ioo_add_one_right_eq_Ioc, Finset.Ioc_self, prod_empty, mul_one]
    rw [hstep]
    calc z (t + 1) ≤ r t * z t + k t := hrec t
      _ ≤ r t * ∑ s ∈ range t, k s * ∏ j ∈ Ioo s t, r j + k t := by
        gcongr
        exact hr t

/-- `lem:retained_scalar_response` (`eq:retained_scalar_response`) for general `β_t ∈ (0, 1)`. -/
theorem retained_scalar_response {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (z k r : ℕ → ℝ) (_hz : ∀ t, 0 ≤ z t) (_hk : ∀ t, 0 ≤ k t) (hr : ∀ t, 0 ≤ r t)
    (hz0 : z 0 = 0) (hrec : ∀ t, z (t + 1) ≤ r t * z t + k t) (T : ℕ) :
    ∑ t ∈ range (T + 1), weight β T t * z t
      ≤ ∑ s ∈ range T, k s * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j := by
  calc ∑ t ∈ range (T + 1), weight β T t * z t
      ≤ ∑ t ∈ range (T + 1), weight β T t * ∑ s ∈ range t, k s * ∏ j ∈ Ioo s t, r j := by
        refine sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_left (scalar_response z k r hr hz0 hrec t)
          (weight_nonneg (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) T t)
    _ = ∑ t ∈ range (T + 1), ∑ s ∈ range t, weight β T t * (k s * ∏ j ∈ Ioo s t, r j) := by
        simp_rw [mul_sum]
    _ = ∑ s ∈ range T, ∑ t ∈ Ioc s T, weight β T t * (k s * ∏ j ∈ Ioo s t, r j) := by
        refine Finset.sum_comm' fun t s => ?_
        simp only [mem_range, mem_Ioc]
        omega
    _ = ∑ s ∈ range T, k s * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j := by
        simp_rw [mul_sum]
        refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
        ring

end

end EMA
