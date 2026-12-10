/-
EMA weights `q_{T,t}` (appendix A, `lem:ema_expansion`).

Paper convention: `q_{T,0} = β^T` and `q_{T,t} = (1-β) β^{T-t}` for `1 ≤ t ≤ T`.
All sums over the history are `∑ t ∈ Finset.range (T+1)`, i.e. `t = 0, …, T`.
The value of `weight β T t` for `t > T` is irrelevant (it never appears in a sum) and is
not used anywhere; with truncated subtraction it equals `1 - β`.
-/
import Mathlib

namespace EMA

open Finset

noncomputable section

/-- The EMA weight `q_{T,t}`. Meaningful only for `t ≤ T`. -/
def weight (β : ℝ) (T t : ℕ) : ℝ :=
  if t = 0 then β ^ T else (1 - β) * β ^ (T - t)

@[simp] lemma weight_zero_right (β : ℝ) (T : ℕ) : weight β T 0 = β ^ T := by
  simp [weight]

lemma weight_of_pos {β : ℝ} {T t : ℕ} (ht : t ≠ 0) :
    weight β T t = (1 - β) * β ^ (T - t) := by
  simp [weight, ht]

/-- Weight recursion `q_{T+1,t} = β q_{T,t}` for `t ≤ T`. -/
lemma weight_succ_of_le (β : ℝ) {T t : ℕ} (ht : t ≤ T) :
    weight β (T + 1) t = β * weight β T t := by
  by_cases h0 : t = 0
  · subst h0; simp [pow_succ, mul_comm]
  · rw [weight_of_pos h0, weight_of_pos h0, show T + 1 - t = (T - t) + 1 by omega, pow_succ]
    ring

/-- Newest weight `q_{T+1,T+1} = 1 - β`. -/
@[simp] lemma weight_succ_self (β : ℝ) (T : ℕ) : weight β (T + 1) (T + 1) = 1 - β := by
  simp [weight]

/-- The weights sum to one, for every real `β` (no range condition needed). -/
theorem weight_sum (β : ℝ) (T : ℕ) : ∑ t ∈ range (T + 1), weight β T t = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, weight_succ_self]
    have : ∑ t ∈ range (T + 1), weight β (T + 1) t = β * ∑ t ∈ range (T + 1), weight β T t := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      exact weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))
    rw [this, ih]; ring

/-- Positivity of the weights for `β ∈ (0,1)` and `0 ≤ t ≤ T`. -/
theorem weight_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (T t : ℕ) : 0 < weight β T t := by
  unfold weight
  split_ifs
  · exact pow_pos hβ0 _
  · exact mul_pos (by linarith) (pow_pos hβ0 _)

lemma weight_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (T t : ℕ) : 0 ≤ weight β T t := by
  unfold weight
  split_ifs
  · exact pow_nonneg hβ0 _
  · exact mul_nonneg (by linarith) (pow_nonneg hβ0 _)

end

end EMA
