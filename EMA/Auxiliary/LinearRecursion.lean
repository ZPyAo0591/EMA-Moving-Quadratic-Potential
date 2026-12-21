/-
Unrolling of scalar affine recursions `x_{n+1} = c (x_n + d_n)` from a restart time `T₀`.
Used for `eq:retained_center_potential`, `eq:retained_online_potential` and `eq:energy_dispersion`.
-/
import Mathlib

namespace EMA

open Finset

/-- If `x_{n+1} = c (x_n + d_n)` for all `n`, then
`x_{T₀+k} = c^k x_{T₀} + ∑_{t=T₀}^{T₀+k-1} c^{T₀+k-t} d_t`. -/
theorem affine_recursion_unroll {x d : ℕ → ℝ} {c : ℝ} (h : ∀ n, x (n + 1) = c * (x n + d n))
    (T₀ k : ℕ) :
    x (T₀ + k) = c ^ k * x T₀ + ∑ t ∈ Ico T₀ (T₀ + k), c ^ (T₀ + k - t) * d t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hS : ∑ t ∈ Ico T₀ (T₀ + k), c ^ (T₀ + k + 1 - t) * d t
        = c * ∑ t ∈ Ico T₀ (T₀ + k), c ^ (T₀ + k - t) * d t := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have := (mem_Ico.mp ht).2
      rw [show T₀ + k + 1 - t = (T₀ + k - t) + 1 by omega, pow_succ]; ring
    rw [← add_assoc, h, ih, sum_Ico_succ_top (by omega : T₀ ≤ T₀ + k), hS,
      show T₀ + k + 1 - (T₀ + k) = 1 by omega, pow_one, pow_succ]
    ring

/-- Same as `affine_recursion_unroll`, written for `T₀ ≤ T`. -/
theorem affine_recursion_unroll' {x d : ℕ → ℝ} {c : ℝ} (h : ∀ n, x (n + 1) = c * (x n + d n))
    {T₀ T : ℕ} (hT : T₀ ≤ T) :
    x T = c ^ (T - T₀) * x T₀ + ∑ t ∈ Ico T₀ T, c ^ (T - t) * d t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [affine_recursion_unroll h T₀ k, Nat.add_sub_cancel_left]

end EMA
