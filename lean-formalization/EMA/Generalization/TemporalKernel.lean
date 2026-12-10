/-
`lem:temporal_correlation_kernel` (appendix E).

`χ_T(β,r) = (1-β)² ∑_{s,t=0}^{T-1} β^{s+t} r^{|s-t|}`
`        = (1-β)/(1+β) (1 - β^{2T} + 2 ∑_{j=1}^{T-1} (βr)^j (1 - β^{2(T-j)}))`
(`eq:finite_memory_variance`), and
`χ(β,r) = lim_{T→∞} χ_T(β,r) = (1-β)(1+βr)/((1+β)(1-βr))` (`eq:memory_variance_ratio`).

`chiT` is defined in `EMA.Generalization.Defs`, with `|s-t| = Int.natAbs (s - t)` and Lean's
`r^0 = 1` (in particular `0^0 = 1`, as in the paper). `∑_{j=1}^{T-1}` is `Finset.Ico 1 T`.
-/
import EMA.Generalization.Defs

namespace EMA

open Finset Filter Topology

noncomputable section

/-- The limiting kernel `χ(β,r) = (1-β)(1+βr)/((1+β)(1-βr))` of `eq:memory_variance_ratio`. -/
def chiLim (β r : ℝ) : ℝ := (1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r))

/-- The double sum `D_T = ∑_{s,t<T} β^{s+t} r^{|s-t|}` (so `χ_T = (1-β)² D_T`). -/
private def corrSum (β r : ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ range T, ∑ t ∈ range T, β ^ (s + t) * r ^ (Int.natAbs ((s : ℤ) - t))

/-- Off-diagonal border of the double sum, reflected: `∑_{s<T} β^{s+T} r^{T-s}`. -/
private lemma border_eq (β r : ℝ) (T : ℕ) :
    ∑ s ∈ range T, β ^ (s + T) * r ^ (Int.natAbs ((s : ℤ) - T))
      = ∑ j ∈ range T, (β * r) ^ (j + 1) * β ^ (2 * (T - (j + 1))) := by
  rw [← sum_range_reflect (fun s => β ^ (s + T) * r ^ (Int.natAbs ((s : ℤ) - T))) T]
  refine sum_congr rfl fun j hj => ?_
  have hjT : j < T := mem_range.mp hj
  have h1 : Int.natAbs (((T - 1 - j : ℕ) : ℤ) - T) = j + 1 := by omega
  have h2 : T - 1 - j + T = (j + 1) + 2 * (T - (j + 1)) := by omega
  simp only [h1, h2, pow_add, mul_pow]
  ring

private lemma border_eq' (β r : ℝ) (T : ℕ) :
    ∑ t ∈ range T, β ^ (T + t) * r ^ (Int.natAbs ((T : ℤ) - t))
      = ∑ j ∈ range T, (β * r) ^ (j + 1) * β ^ (2 * (T - (j + 1))) := by
  rw [← border_eq]
  refine sum_congr rfl fun s _ => ?_
  rw [add_comm T s, show ((T : ℤ) - s) = -((s : ℤ) - T) by ring, Int.natAbs_neg]

private lemma corrSum_succ (β r : ℝ) (T : ℕ) :
    corrSum β r (T + 1) = corrSum β r T + β ^ (2 * T)
      + 2 * ∑ j ∈ range T, (β * r) ^ (j + 1) * β ^ (2 * (T - (j + 1))) := by
  unfold corrSum
  rw [sum_range_succ]
  simp_rw [sum_range_succ (fun t => β ^ (_ + t) * r ^ (Int.natAbs ((_ : ℤ) - t)))]
  rw [sum_add_distrib, border_eq, border_eq']
  simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one, ← two_mul]
  ring

/-- `A_T = ∑_{j<T} (βr)^j (1 - β^{2(T-j)})`; the closed form is `2 A_T - (1 - β^{2T})`. -/
private def corrA (β r : ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ range T, (β * r) ^ j * (1 - β ^ (2 * (T - j)))

private lemma corrA_succ (β r : ℝ) (T : ℕ) :
    corrA β r (T + 1) = corrA β r T
      + (1 - β ^ 2) * (β ^ (2 * T) + ∑ j ∈ range T, (β * r) ^ (j + 1) * β ^ (2 * (T - (j + 1)))) := by
  unfold corrA
  have h1 : ∑ j ∈ range T, (β * r) ^ j * (1 - β ^ (2 * (T + 1 - j)))
      = ∑ j ∈ range T, (β * r) ^ j * (1 - β ^ (2 * (T - j)))
        + (1 - β ^ 2) * ∑ j ∈ range T, (β * r) ^ j * β ^ (2 * (T - j)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have : 2 * (T + 1 - j) = 2 * (T - j) + 2 := by
      have := mem_range.mp hj; omega
    rw [this, pow_add]; ring
  have h2 : ∑ j ∈ range (T + 1), (β * r) ^ j * β ^ (2 * (T - j))
      = ∑ j ∈ range T, (β * r) ^ (j + 1) * β ^ (2 * (T - (j + 1))) + β ^ (2 * T) := by
    rw [sum_range_succ']; simp
  rw [sum_range_succ, h1, show T + 1 - T = 1 by omega]
  rw [sum_range_succ] at h2
  simp only [Nat.sub_self, mul_zero, pow_zero, mul_one] at h2
  rw [show (β * r) ^ T * (1 - β ^ (2 * 1)) = (1 - β ^ 2) * (β * r) ^ T by ring]
  linear_combination (1 - β ^ 2) * h2

private lemma corrSum_identity (β r : ℝ) (T : ℕ) :
    (1 - β ^ 2) * corrSum β r T = 2 * corrA β r T - (1 - β ^ (2 * T)) := by
  induction T with
  | zero => simp [corrSum, corrA]
  | succ T ih =>
    rw [corrSum_succ, corrA_succ, show 2 * (T + 1) = 2 * T + 2 by ring, pow_add]
    linear_combination ih

/-- `∑_{j=1}^{T-1} g_j = ∑_{j<T} g_j - g_0` for the closed-form summand (also at `T = 0`). -/
private lemma Ico_eq_corrA (β r : ℝ) (T : ℕ) :
    ∑ j ∈ Ico 1 T, (β * r) ^ j * (1 - β ^ (2 * (T - j))) = corrA β r T - (1 - β ^ (2 * T)) := by
  unfold corrA
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [sum_Ico_eq_sub _ hT]; simp

/-- `eq:finite_memory_variance`: the closed form of `χ_T(β,r)`, for every real `r` and every
`β ≠ -1` (in particular `β ∈ (0,1)`), and every `T ≥ 0`. -/
theorem chiT_closed_form (β r : ℝ) (hβ : 1 + β ≠ 0) (T : ℕ) :
    chiT β r T = (1 - β) / (1 + β)
      * (1 - β ^ (2 * T) + 2 * ∑ j ∈ Ico 1 T, (β * r) ^ j * (1 - β ^ (2 * (T - j)))) := by
  have key := corrSum_identity β r T
  have hc : chiT β r T = (1 - β) ^ 2 * corrSum β r T := rfl
  rw [hc, Ico_eq_corrA]
  field_simp
  linear_combination (1 - β) * key

/-- The tail term `∑_{j=1}^{T-1} (βr)^j β^{2(T-j)} ≤ T β^T` for `β, r ∈ [0,1]`. -/
private lemma tail_le {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) :
    ∑ j ∈ Ico 1 T, (β * r) ^ j * β ^ (2 * (T - j)) ≤ T * β ^ T := by
  calc ∑ j ∈ Ico 1 T, (β * r) ^ j * β ^ (2 * (T - j))
      ≤ ∑ j ∈ Ico 1 T, β ^ T := by
        refine sum_le_sum fun j hj => ?_
        have hjT : j < T := (mem_Ico.mp hj).2
        calc (β * r) ^ j * β ^ (2 * (T - j)) ≤ β ^ j * β ^ (2 * (T - j)) := by
              gcongr
              exact mul_le_of_le_one_right hβ0 hr1
          _ = β ^ (j + 2 * (T - j)) := by rw [pow_add]
          _ ≤ β ^ T := pow_le_pow_of_le_one hβ0 hβ1 (by omega)
    _ = ((T - 1 : ℕ) : ℝ) * β ^ T := by simp
    _ ≤ T * β ^ T := by
        gcongr
        exact_mod_cast Nat.sub_le T 1

/-- `eq:memory_variance_ratio`: for `0 < β < 1` and `r ∈ [0,1]`,
`χ_T(β,r) → (1-β)(1+βr)/((1+β)(1-βr))` as `T → ∞`. -/
theorem chiT_tendsto {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (chiT β r) atTop (𝓝 (chiLim β r)) := by
  have hβr0 : 0 ≤ β * r := mul_nonneg hβ0.le hr0
  have hβr1 : β * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hβ0.le hr1) hβ1
  -- geometric part
  have hgeo : Tendsto (fun T : ℕ => ∑ j ∈ Ico 1 T, (β * r) ^ j) atTop
      (𝓝 ((1 - β * r)⁻¹ - 1)) := by
    have h := ((hasSum_geometric_of_lt_one hβr0 hβr1).tendsto_sum_nat).sub_const 1
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [sum_Ico_eq_sub _ hT]; simp
  -- tail part
  have htail : Tendsto (fun T : ℕ => ∑ j ∈ Ico 1 T, (β * r) ^ j * β ^ (2 * (T - j))) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun T => sum_nonneg fun j _ => by positivity)
      (fun T => tail_le hβ0.le hβ1.le hr0 hr1 T) ?_
    exact tendsto_self_mul_const_pow_of_lt_one hβ0.le hβ1
  have hpow : Tendsto (fun T : ℕ => β ^ (2 * T)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by nlinarith)
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).add
      ((hgeo.sub htail).const_mul 2)).const_mul ((1 - β) / (1 + β))
  have hval : (1 - β) / (1 + β) * (1 - 0 + 2 * ((1 - β * r)⁻¹ - 1 - 0)) = chiLim β r := by
    unfold chiLim
    have : 1 - β * r ≠ 0 := by linarith
    have : 1 + β ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr fun T => ?_
  rw [chiT_closed_form β r (by linarith) T]
  congr 2
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

/-- `lem:temporal_correlation_kernel`: both clauses, for `0 < β < 1` and `r ∈ [0,1]`. -/
theorem temporal_correlation_kernel {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (∀ T : ℕ, chiT β r T = (1 - β) ^ 2 * ∑ s ∈ range T, ∑ t ∈ range T,
        β ^ (s + t) * r ^ (Int.natAbs ((s : ℤ) - t))) ∧
    (∀ T : ℕ, chiT β r T = (1 - β) / (1 + β)
      * (1 - β ^ (2 * T) + 2 * ∑ j ∈ Ico 1 T, (β * r) ^ j * (1 - β ^ (2 * (T - j))))) ∧
    Tendsto (chiT β r) atTop (𝓝 ((1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r)))) :=
  ⟨fun _ => rfl, chiT_closed_form β r (by linarith), chiT_tendsto hβ0 hβ1 hr0 hr1⟩

end

end EMA
