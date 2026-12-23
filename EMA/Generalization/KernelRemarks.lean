/-
Intermediate expressions in the proofs of `lem:temporal_correlation_kernel` and
`lem:response_mass` (appendix E) for general schedules `β : ℕ → ℝ`.

* `chiT_lag_expansion` (`eq:finite_memory_variance`) :
  `χ_T(r) = q_T^{(2)} + 2 ∑_{j=1}^{T-1} r^j ∑_{s=1}^{T-j} q_{T,s} q_{T,s+j}`.
* `response_first_mass_middle` : the middle expression of `eq:response_first_mass`,
  `∑_{s=0}^{T-1} H_{T,s}(r) = ∑_{t=1}^T q_{T,t} ∑_{j=0}^{t-1} r^j`.
-/
import EMA.Generalization.ResponseMass

namespace EMA

open Finset

noncomputable section

/-- Generic lag expansion for any sequence `q : ℕ → ℝ`:
`∑_{s,t=1}^T q_s q_t r^{|s-t|} = ∑_{s=1}^T q_s² + 2 ∑_{j=1}^{T-1} r^j ∑_{s=1}^{T-j} q_s q_{s+j}`. -/
lemma double_sum_lag_expansion (q : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T, q s * q t * r ^ (Int.natAbs ((s : ℤ) - t))
      = ∑ s ∈ Icc 1 T, q s ^ 2
        + 2 * ∑ j ∈ Ico 1 T, r ^ j * ∑ s ∈ Icc 1 (T - j), q s * q (s + j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hL : ∑ s ∈ Icc 1 (T + 1), ∑ t ∈ Icc 1 (T + 1), q s * q t * r ^ (Int.natAbs ((s : ℤ) - t))
        = (∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T, q s * q t * r ^ (Int.natAbs ((s : ℤ) - t)))
          + q (T + 1) ^ 2
          + 2 * ∑ s ∈ Icc 1 T, q s * q (T + 1) * r ^ (T + 1 - s) := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1)]
      simp_rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1)]
      rw [sum_add_distrib]
      have hdiag : q (T + 1) * q (T + 1) * r ^ (Int.natAbs (((T + 1 : ℕ) : ℤ) - (T + 1 : ℕ)))
          = q (T + 1) ^ 2 := by
        simp [sq]
      have hrow : ∑ s ∈ Icc 1 T, q s * q (T + 1) * r ^ (Int.natAbs ((s : ℤ) - (T + 1 : ℕ)))
          = ∑ s ∈ Icc 1 T, q s * q (T + 1) * r ^ (T + 1 - s) := by
        refine sum_congr rfl fun s hs => ?_
        have := (mem_Icc.mp hs).2
        rw [show Int.natAbs ((s : ℤ) - ((T + 1 : ℕ) : ℤ)) = T + 1 - s by omega]
      have hcol : ∑ t ∈ Icc 1 T, q (T + 1) * q t * r ^ (Int.natAbs (((T + 1 : ℕ) : ℤ) - t))
          = ∑ s ∈ Icc 1 T, q s * q (T + 1) * r ^ (T + 1 - s) := by
        refine sum_congr rfl fun s hs => ?_
        have := (mem_Icc.mp hs).2
        rw [show Int.natAbs (((T + 1 : ℕ) : ℤ) - s) = T + 1 - s by omega]
        ring
      rw [hdiag, hrow, hcol]
      ring
    have hR : ∑ j ∈ Ico 1 (T + 1), r ^ j * ∑ s ∈ Icc 1 (T + 1 - j), q s * q (s + j)
        = (∑ j ∈ Ico 1 T, r ^ j * ∑ s ∈ Icc 1 (T - j), q s * q (s + j))
          + ∑ s ∈ Icc 1 T, q s * q (T + 1) * r ^ (T + 1 - s) := by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [sum_Ico_succ_top hT]
        have hstep : ∀ j ∈ Ico 1 T,
            r ^ j * ∑ s ∈ Icc 1 (T + 1 - j), q s * q (s + j)
              = r ^ j * ∑ s ∈ Icc 1 (T - j), q s * q (s + j)
                + r ^ j * (q (T + 1 - j) * q (T + 1)) := by
          intro j hj
          have hj1 := (mem_Ico.mp hj).1
          have hjT := (mem_Ico.mp hj).2
          rw [show T + 1 - j = (T - j) + 1 by omega,
            sum_Icc_succ_top (by omega : 1 ≤ T - j + 1),
            show (T - j + 1) + j = T + 1 by omega, mul_add]
        rw [sum_congr rfl hstep, sum_add_distrib]
        have hlast : r ^ T * ∑ s ∈ Icc 1 (T + 1 - T), q s * q (s + T)
            = r ^ T * (q 1 * q (T + 1)) := by
          rw [show T + 1 - T = 1 by omega, Icc_self, sum_singleton,
            show 1 + T = T + 1 by omega]
        rw [hlast]
        have hborder : (∑ j ∈ Ico 1 T, r ^ j * (q (T + 1 - j) * q (T + 1)))
            + r ^ T * (q 1 * q (T + 1))
            = ∑ s ∈ Icc 1 T, q s * q (T + 1) * r ^ (T + 1 - s) := by
          have hIcc : ∑ j ∈ Icc 1 T, r ^ j * (q (T + 1 - j) * q (T + 1))
              = (∑ j ∈ Ico 1 T, r ^ j * (q (T + 1 - j) * q (T + 1)))
                + r ^ T * (q 1 * q (T + 1)) := by
            rw [show Icc 1 T = Ico 1 (T + 1) by ext x; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_succ_top hT, show T + 1 - T = 1 by omega]
          rw [← hIcc]
          refine sum_bij (fun j _ => T + 1 - j) (fun j hj => ?_) (fun a ha b hb h => ?_)
            (fun s hs => ⟨T + 1 - s, ?_, by simp only [mem_Icc] at hs; omega⟩) (fun j hj => ?_)
          · simp only [mem_Icc] at hj ⊢; omega
          · simp only [mem_Icc] at ha hb; omega
          · simp only [mem_Icc] at hs ⊢; omega
          · simp only [mem_Icc] at hj
            rw [show T + 1 - (T + 1 - j) = j by omega]
            ring
        linarith
    rw [hL, ih, sum_Icc_succ_top (by omega : 1 ≤ T + 1), hR]
    ring

/-- `eq:finite_memory_variance`: lag expansion of `χ_T(r)` for any schedule `β : ℕ → ℝ`. -/
theorem chiT_lag_expansion (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    chiT β r T = weightSqMass β T
      + 2 * ∑ j ∈ Ico 1 T, r ^ j * ∑ s ∈ Icc 1 (T - j), weight β T s * weight β T (s + j) :=
  double_sum_lag_expansion (weight β T) r T

/-- Middle expression of `eq:response_first_mass`:
`∑_{s=0}^{T-1} H_{T,s}(r) = ∑_{t=1}^T q_{T,t} ∑_{j=0}^{t-1} r^j`. -/
theorem response_first_mass_middle (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s
      = ∑ t ∈ Icc 1 T, weight β T t * ∑ j ∈ range t, r ^ j := by
  unfold responseKernel
  have hswap : ∑ s ∈ range T, ∑ t ∈ Icc (s + 1) T, weight β T t * r ^ (t - 1 - s)
      = ∑ t ∈ Icc 1 T, ∑ s ∈ range t, weight β T t * r ^ (t - 1 - s) := by
    refine Finset.sum_comm' fun s t => ?_
    simp only [mem_range, mem_Icc]
    omega
  rw [hswap]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sum_range_reflect (fun j => r ^ j) t]

end

end EMA
