/-
Unrolling of time-varying scalar affine recursions `x_{n+1} = c_n (x_n + d_n)` from a restart
time `T₀`. Used for `eq:retained_center_potential`, `eq:retained_online_potential`, and
`eq:energy_dispersion` under general deterministic schedules `β : ℕ → ℝ`.
-/
import Mathlib

namespace EMA

open Finset

/-- If `x_{n+1} = c_n (x_n + d_n)` for all `n`, then
`x_{T₀+k} = (∏_{j=T₀}^{T₀+k-1} c_j) x_{T₀} + ∑_{t=T₀}^{T₀+k-1} (∏_{j=t}^{T₀+k-1} c_j) d_t`. -/
theorem affine_recursion_unroll {x d c : ℕ → ℝ}
    (h : ∀ n, x (n + 1) = c n * (x n + d n)) (T₀ k : ℕ) :
    x (T₀ + k) = (∏ j ∈ Ico T₀ (T₀ + k), c j) * x T₀
      + ∑ t ∈ Ico T₀ (T₀ + k), (∏ j ∈ Ico t (T₀ + k), c j) * d t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprod : ∀ s ≤ T₀ + k,
        ∏ j ∈ Ico s (T₀ + k + 1), c j = (∏ j ∈ Ico s (T₀ + k), c j) * c (T₀ + k) := by
      intro s hs
      have hIco : Ico s (T₀ + k + 1) = insert (T₀ + k) (Ico s (T₀ + k)) := by
        ext j
        simp only [mem_Ico, mem_insert]
        omega
      have hnot : T₀ + k ∉ Ico s (T₀ + k) := by simp
      rw [hIco, prod_insert hnot, mul_comm]
    have hS : ∑ t ∈ Ico T₀ (T₀ + k), (∏ j ∈ Ico t (T₀ + k + 1), c j) * d t
        = c (T₀ + k) * ∑ t ∈ Ico T₀ (T₀ + k), (∏ j ∈ Ico t (T₀ + k), c j) * d t := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [hprod t (Nat.le_of_lt (mem_Ico.mp ht).2)]
      ring
    have hlast : ∏ j ∈ Ico (T₀ + k) (T₀ + k + 1), c j = c (T₀ + k) := by
      rw [hprod (T₀ + k) le_rfl]
      simp
    rw [← add_assoc, h, ih, sum_Ico_succ_top (by omega : T₀ ≤ T₀ + k), hS, hlast,
      hprod T₀ (by omega : T₀ ≤ T₀ + k)]
    ring

/-- Same as `affine_recursion_unroll`, written for `T₀ ≤ T`. -/
theorem affine_recursion_unroll' {x d c : ℕ → ℝ}
    (h : ∀ n, x (n + 1) = c n * (x n + d n)) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    x T = (∏ j ∈ Ico T₀ T, c j) * x T₀
      + ∑ t ∈ Ico T₀ T, (∏ j ∈ Ico t T, c j) * d t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  exact affine_recursion_unroll h T₀ k

end EMA
