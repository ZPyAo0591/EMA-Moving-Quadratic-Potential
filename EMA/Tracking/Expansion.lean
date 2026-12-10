/-
EMA expansion and lag identities (appendix A, `lem:ema_expansion` and its proof).

Formalized:
* `ema_eq_weighted`      : `w̃_T = ∑_{t=0}^T q_{T,t} w_t` for any sequence and any real `β`.
* `ema_online_eq`        : `w̃_T = w_0 - ∑_{t<T} α_t (1 - β^{T-t}) u_t`.
* `ema_expansion`        : the full statement of `lem:ema_expansion` for `β ∈ (0,1)`.
* `lag_online_eq`        : `eq:lag_expansion`, `w̃_T - w_T = ∑_{t<T} α_t β^{T-t} u_t`.
* `lag_online_restart`   : `eq:tracking_restart`.
* `lag_succ`             : `eq:tracking_recursion`, `w̃_{t+1} - w_{t+1} = β (w̃_t - w_{t+1})`.
* `lag_online_succ`      : `w̃_{t+1} - w_{t+1} = β (w̃_t - w_t + α_t u_t)`.
* `tracking_inverse`     : `eq:tracking_inverse` (needs `β ≠ 0`).
-/
import EMA.Foundations.Dynamics

namespace EMA

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `w̃_T = ∑_{t=0}^T q_{T,t} w_t` (first equality of `eq:ema_weighted_average`). -/
theorem ema_eq_weighted (β : ℝ) (w : ℕ → E) (T : ℕ) :
    ema β w T = ∑ t ∈ range (T + 1), weight β T t • w t := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ema_succ, ih, sum_range_succ (n := T + 1), weight_succ_self, smul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht)), mul_smul]

/-- `w̃_T = w_0 - ∑_{t<T} α_t (1 - β^{T-t}) u_t` (second equality of
`eq:ema_weighted_average`), for every real `β`. -/
theorem ema_online_eq (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    ema β (online w₀ α u) T = w₀ - ∑ t ∈ range T, (α t * (1 - β ^ (T - t))) • u t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have key : ∑ t ∈ range T, (α t * (1 - β ^ (T + 1 - t))) • u t
        = β • ∑ t ∈ range T, (α t * (1 - β ^ (T - t))) • u t
          + (1 - β) • ∑ t ∈ range T, α t • u t := by
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have : T + 1 - t = (T - t) + 1 := by have := mem_range.mp ht; omega
      rw [this, pow_succ, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    have hT : T + 1 - T = 1 := by omega
    rw [ema_succ, ih, online_eq, sum_range_succ, sum_range_succ, hT, pow_one, key]
    module

/-- **`lem:ema_expansion`** (appendix A). For `β ∈ (0,1)` and every horizon `T ≥ 0`:
the weights `q_{T,t}` (`0 ≤ t ≤ T`) are positive and sum to one, and
`w̃_T = ∑_{t=0}^T q_{T,t} w_t = w_0 - ∑_{t=0}^{T-1} α_t (1 - β^{T-t}) u_t`.
The learning rates are arbitrary reals (the paper's `α_t > 0` is not needed). -/
theorem ema_expansion {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) (T : ℕ) :
    (∀ t ≤ T, 0 < weight β T t) ∧
    ∑ t ∈ range (T + 1), weight β T t = 1 ∧
    ema β (online w₀ α u) T = ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t ∧
    ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t
      = w₀ - ∑ t ∈ range T, (α t * (1 - β ^ (T - t))) • u t :=
  ⟨fun t _ => weight_pos hβ0 hβ1 T t, weight_sum β T, ema_eq_weighted β _ T,
    (ema_eq_weighted β _ T).symm.trans (ema_online_eq β w₀ α u T)⟩

/-- `eq:lag_expansion`: `w̃_T - w_T = ∑_{t<T} α_t β^{T-t} u_t`. -/
theorem lag_online_eq (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    lag β (online w₀ α u) T = ∑ t ∈ range T, (α t * β ^ (T - t)) • u t := by
  simp only [lag, ema_online_eq, online_eq]
  rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sub_smul]; congr 1; ring

/-- `eq:tracking_recursion` (first form), valid for any sequence:
`w̃_{t+1} - w_{t+1} = β (w̃_t - w_{t+1})`. -/
theorem lag_succ (β : ℝ) (w : ℕ → E) (t : ℕ) :
    lag β w (t + 1) = β • (ema β w t - w (t + 1)) := by
  simp only [lag, ema_succ]
  module

/-- `eq:tracking_recursion` (second form): `w̃_{t+1} - w_{t+1} = β (w̃_t - w_t + α_t u_t)`. -/
theorem lag_online_succ (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    lag β (online w₀ α u) (t + 1) = β • (lag β (online w₀ α u) t + α t • u t) := by
  rw [lag_succ, online_succ]
  simp only [lag]
  module

/-- `eq:tracking_inverse`: for `β ≠ 0`,
`α_t u_t = β⁻¹ (w̃_{t+1} - w_{t+1}) - (w̃_t - w_t)`. -/
theorem tracking_inverse {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    α t • u t = β⁻¹ • lag β (online w₀ α u) (t + 1) - lag β (online w₀ α u) t := by
  rw [lag_online_succ, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  abel

/-- `eq:tracking_restart`: for `T = T₀ + k`,
`w̃_T - w_T = β^{T-T₀} (w̃_{T₀} - w_{T₀}) + ∑_{t=T₀}^{T-1} α_t β^{T-t} u_t`. -/
theorem lag_online_restart (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T₀ k : ℕ) :
    lag β (online w₀ α u) (T₀ + k) = β ^ k • lag β (online w₀ α u) T₀
      + ∑ t ∈ Ico T₀ (T₀ + k), (α t * β ^ (T₀ + k - t)) • u t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hS : ∑ t ∈ Ico T₀ (T₀ + k), (α t * β ^ (T₀ + k + 1 - t)) • u t
        = β • ∑ t ∈ Ico T₀ (T₀ + k), (α t * β ^ (T₀ + k - t)) • u t := by
      rw [smul_sum]
      refine sum_congr rfl fun t ht => ?_
      have := (mem_Ico.mp ht).2
      rw [show T₀ + k + 1 - t = (T₀ + k - t) + 1 by omega, pow_succ, smul_smul]
      congr 1; ring
    rw [← add_assoc, lag_online_succ, ih, sum_Ico_succ_top (by omega : T₀ ≤ T₀ + k), hS,
      Nat.add_sub_cancel_left, pow_one, pow_succ]
    module

end EMA
