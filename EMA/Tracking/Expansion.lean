/-
EMA expansion and lag identities for a general schedule `β : ℕ → ℝ`
(appendix A, `lem:ema_expansion` and its proof).
-/
import EMA.Foundations.Dynamics

namespace EMA

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `w̃_T = ∑_{t=0}^T q_{T,t} w_t` for any schedule `β : ℕ → ℝ`. -/
theorem ema_eq_weighted (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) :
    ema β w T = ∑ t ∈ range (T + 1), weight β T t • w t := by
  induction T with
  | zero => simp [weight]
  | succ T ih =>
    rw [ema_succ, ih, sum_range_succ (n := T + 1), weight_succ_self, smul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht)), mul_smul]

/-- `w̃_T = w_0 - ∑_{t<T} α_t (1 - β_{t:T}) u_t` for any schedule `β : ℕ → ℝ`. -/
theorem ema_online_eq (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    ema β (online w₀ α u) T
      = w₀ - ∑ t ∈ range T, (α t * (1 - retProd β t T)) • u t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have key : ∑ t ∈ range T, (α t * (1 - retProd β t (T + 1))) • u t
        = β T • ∑ t ∈ range T, (α t * (1 - retProd β t T)) • u t
          + (1 - β T) • ∑ t ∈ range T, α t • u t := by
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hle : t ≤ T := Nat.le_of_lt (mem_range.mp ht)
      rw [retProd_succ_right β hle, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    rw [ema_succ, ih, online_eq, sum_range_succ, sum_range_succ,
      retProd_succ_right β (le_refl T), retProd_self, one_mul, key]
    module

/-- **`lem:ema_expansion`** (appendix A, general schedule `β_t ∈ (0, 1)`). -/
theorem ema_expansion {β : ℕ → ℝ} (hβ0 : ∀ k, 0 < β k) (hβ1 : ∀ k, β k < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    (∀ t ≤ T, 0 < weight β T t) ∧
    ∑ t ∈ range (T + 1), weight β T t = 1 ∧
    ema β (online w₀ α u) T = ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t ∧
    ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t
      = w₀ - ∑ t ∈ range T, (α t * (1 - retProd β t T)) • u t :=
  ⟨fun t _ => weight_pos hβ0 hβ1 T t, weight_sum β T, ema_eq_weighted β _ T,
    (ema_eq_weighted β _ T).symm.trans (ema_online_eq β w₀ α u T)⟩

/-- `eq:lag_expansion`: `w̃_T - w_T = ∑_{t<T} α_t β_{t:T} u_t`. -/
theorem lag_online_eq (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    lag β (online w₀ α u) T = ∑ t ∈ range T, (α t * retProd β t T) • u t := by
  simp only [lag, ema_online_eq, online_eq]
  rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sub_smul]; congr 1; ring

/-- `eq:tracking_recursion` (first form): `w̃_{t+1} - w_{t+1} = β_t (w̃_t - w_{t+1})`. -/
theorem lag_succ (β : ℕ → ℝ) (w : ℕ → E) (t : ℕ) :
    lag β w (t + 1) = β t • (ema β w t - w (t + 1)) := by
  simp only [lag, ema_succ]
  module

/-- `eq:tracking_recursion` (online form): `w̃_{t+1} - w_{t+1} = β_t (w̃_t - w_t + α_t u_t)`. -/
theorem lag_online_succ (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    lag β (online w₀ α u) (t + 1)
      = β t • (lag β (online w₀ α u) t + α t • u t) := by
  rw [lag_succ, online_succ]
  simp only [lag]
  module

/-- `eq:tracking_inverse` for `β_t ≠ 0`. -/
theorem tracking_inverse {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) (t : ℕ) :
    α t • u t = (β t)⁻¹ • lag β (online w₀ α u) (t + 1) - lag β (online w₀ α u) t := by
  rw [lag_online_succ, smul_smul, inv_mul_cancel₀ (hβ t), one_smul]
  abel

/-- `eq:tracking_restart`:
`w̃_{T₀+k} - w_{T₀+k} = β_{T₀:T₀+k} (w̃_{T₀} - w_{T₀}) + ∑_{t=T₀}^{T₀+k-1} α_t β_{t:T₀+k} u_t`. -/
theorem lag_online_restart (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T₀ k : ℕ) :
    lag β (online w₀ α u) (T₀ + k)
      = retProd β T₀ (T₀ + k) • lag β (online w₀ α u) T₀
        + ∑ t ∈ Ico T₀ (T₀ + k), (α t * retProd β t (T₀ + k)) • u t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega, lag_online_succ, ih,
      sum_Ico_succ_top (by omega : T₀ ≤ T₀ + k),
      retProd_succ_right β (by omega : T₀ ≤ T₀ + k),
      retProd_succ_right β (le_refl (T₀ + k)), retProd_self, one_mul]
    rw [smul_add, smul_add, smul_smul, mul_comm (β (T₀ + k)), smul_sum]
    have hsum : ∑ t ∈ Ico T₀ (T₀ + k), (α t * retProd β t (T₀ + k + 1)) • u t
        = ∑ t ∈ Ico T₀ (T₀ + k), β (T₀ + k) • ((α t * retProd β t (T₀ + k)) • u t) := by
      refine sum_congr rfl fun t ht => ?_
      rw [retProd_succ_right β (Nat.le_of_lt (mem_Ico.mp ht).2), smul_smul]
      congr 1; ring
    rw [hsum, smul_smul, mul_comm (β (T₀ + k)) (α (T₀ + k))]
    abel

end EMA
