/-
Historical kernel `K_T`, normalized kernel `M_T`, lower triangular Gram factor `R_T = B_T^{-1}`,
tridiagonal characteristic polynomial `P_t(x)`, and `Σ_T = U_T K_T U_Tᵀ` for a general
deterministic schedule `β : ℕ → ℝ` (appendix C, `thm:geometry_energy`).
-/
import EMA.Geometry.HistoricalCovariance

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma histKernel_comm (β : ℕ → ℝ) (T i j : ℕ) :
    histKernel β T i j = histKernel β T j i := by
  simp [histKernel, min_comm, max_comm]

lemma histKernel_self_right (β : ℕ → ℝ) (T j : ℕ) (hj : j ≤ T) :
    histKernel β T T j = 0 := by
  simp [histKernel, max_eq_left hj]

lemma histKernel_succ {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) {T i j : ℕ}
    (hi : i ≤ T) (hj : j ≤ T) :
    histKernel β (T + 1) i j
      = β T * histKernel β T i j
        + (1 - β T) / β T * (retProd β i (T + 1) * retProd β j (T + 1)) := by
  unfold histKernel
  have hp : retProd β i (T + 1) * retProd β j (T + 1)
      = retProd β (min i j) T * retProd β (max i j) T * (β T) ^ 2 := by
    rw [retProd_succ_right β hi, retProd_succ_right β hj]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  rw [hp, retProd_succ_right β (le_trans (min_le_left i j) hi),
    retProd_succ_right β (max_le hi hj)]
  field_simp [hβ T]
  ring

lemma histKernel_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (T i j : ℕ) :
    0 ≤ histKernel β T i j :=
  mul_nonneg (retProd_nonneg hβ0 _ _) (sub_nonneg.mpr (retProd_le_one hβ0 hβ1 _ _))

/-- Subdiagonal coefficient `a_t = √(β_{t-1} (1 - β_t) / (1 - β_{t-1}))`
(`eq:geometry_characteristic`). -/
def varrho (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (β (t - 1) * (1 - β t) / (1 - β (t - 1)))

/-- Normalized kernel `(M_T)_{ij} = (K_T)_{ij} / √((1 - β_i) β_{i:T} (1 - β_j) β_{j:T})`. -/
def normKernel (β : ℕ → ℝ) (T i j : ℕ) : ℝ :=
  histKernel β T i j /
    Real.sqrt ((1 - β i) * retProd β i T * ((1 - β j) * retProd β j T))

/-- Recursive function `P_t(x)` from `eq:geometry_characteristic`.
The determinant identity and extreme-root equivalence are stated in GeometryEnergy.lean. -/
def charPoly (β : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 1 - x
  | t + 2, x =>
    (1 + (varrho β (t + 1)) ^ 2 - x) * charPoly β (t + 1) x
      - (varrho β (t + 1)) ^ 2 * charPoly β t x

/-- Quadratic form identity for `K_T` through the lag weights. -/
theorem kernel_quadratic {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (a : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j)
      = ∑ s ∈ range T, lagWeight β T s * (∑ i ∈ range (s + 1), retProd β i (s + 1) * a i) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    set L := ∑ i ∈ range (T + 1), retProd β i (T + 1) * a i
    have hR : ∑ s ∈ range (T + 1), lagWeight β (T + 1) s *
        (∑ i ∈ range (s + 1), retProd β i (s + 1) * a i) ^ 2
        = β T * ∑ s ∈ range T, lagWeight β T s *
          (∑ i ∈ range (s + 1), retProd β i (s + 1) * a i) ^ 2 + (1 - β T) / β T * L ^ 2 := by
      rw [sum_range_succ, lagWeight_last, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [lagWeight_succ β (mem_range.mp hs)]
      ring
    have hK : ∀ i ∈ range (T + 1), ∀ j ∈ range (T + 1),
        histKernel β (T + 1) i j * (a i * a j)
          = β T * (histKernel β T i j * (a i * a j))
            + (1 - β T) / β T * ((retProd β i (T + 1) * a i) * (retProd β j (T + 1) * a j)) := by
      intro i hi j hj
      rw [histKernel_succ hβ (Nat.lt_succ_iff.mp (mem_range.mp hi))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      ring
    have hL2 : L ^ 2 = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
        (retProd β i (T + 1) * a i) * (retProd β j (T + 1) * a j) := by
      rw [sq, sum_mul_sum]
    have hB : ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), histKernel β T i j * (a i * a j)
        = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j) := by
      rw [sum_range_succ]
      have h1 : ∑ j ∈ range (T + 1), histKernel β T T j * (a T * a j) = 0 :=
        sum_eq_zero fun j hj => by
          rw [histKernel_self_right β T j (Nat.lt_succ_iff.mp (mem_range.mp hj)), zero_mul]
      rw [h1, add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_range_succ, histKernel_comm β T i T,
        histKernel_self_right β T i (mem_range.mp hi).le, zero_mul, add_zero]
    calc ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), histKernel β (T + 1) i j * (a i * a j)
        = β T * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), histKernel β T i j * (a i * a j)
          + (1 - β T) / β T * L ^ 2 := by
          rw [hL2, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j hj => hK i hi j hj
      _ = _ := by rw [hB, ih, hR]

/-- Positive definiteness of `K_T` for `β_t ∈ (0, 1)`. -/
theorem kernel_posDef {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (a : ℕ → ℝ) (T : ℕ) :
    0 ≤ ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j) ∧
      (∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j) = 0 →
        ∀ i < T, a i = 0) := by
  rw [kernel_quadratic (fun t => (hβ0 t).ne')]
  let L := fun s => ∑ i ∈ range s, retProd β i s * a i
  have hp : ∀ s, 0 < lagWeight β T s := lagWeight_pos hβ0 hβ1 T
  have hn : ∀ s ∈ range T, 0 ≤ lagWeight β T s * L (s + 1) ^ 2 :=
    fun s _ => mul_nonneg (hp s).le (sq_nonneg _)
  change 0 ≤ ∑ s ∈ range T, lagWeight β T s * L (s + 1) ^ 2 ∧
    ((∑ s ∈ range T, lagWeight β T s * L (s + 1) ^ 2) = 0 → ∀ i < T, a i = 0)
  refine ⟨sum_nonneg hn, fun h0 => ?_⟩
  rw [sum_eq_zero_iff_of_nonneg hn] at h0
  have hL : ∀ s < T, L (s + 1) = 0 := by
    intro s hs
    have h := h0 s (mem_range.mpr hs)
    have hz := (mul_eq_zero.mp h).resolve_left (hp s).ne'
    nlinarith
  have hstep : ∀ s, L (s + 1) = β s * (L s + a s) := by
    intro s
    simp only [L]
    have h : ∑ i ∈ range s, retProd β i (s + 1) * a i =
        β s * ∑ i ∈ range s, retProd β i s * a i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [retProd_succ_right β (mem_range.mp hi).le]
      ring
    rw [sum_range_succ, retProd_step, h]
    ring
  intro i hi
  have hLi : L i = 0 := by
    cases i with
    | zero => simp [L]
    | succ i => exact hL i (by omega)
  have h := hstep i
  rw [hL i hi, hLi, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hβ0 i).ne'

theorem inner_histCov_kernel {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (T : ℕ) (v : E) :
    inner ℝ v (histCov β (online w₀ α u) T v)
      = ∑ i ∈ range T, ∑ j ∈ range T,
          histKernel β T i j * ((α i * inner ℝ v (u i)) * (α j * inner ℝ v (u j))) := by
  rw [kernel_quadratic hβ, inner_histCov_lag hβ]
  refine sum_congr rfl fun s _ => ?_
  rw [lag_online_eq, inner_sum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]; ring

def kernelOp (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ range T, ∑ j ∈ range T,
    (α i * α j * histKernel β T i j) • InnerProductSpace.rankOne ℝ (u i) (u j)

lemma inner_kernelOp_apply (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (x y : E) :
    inner ℝ (kernelOp β α u T x) y
      = ∑ i ∈ range T, ∑ j ∈ range T,
          α i * α j * histKernel β T i j * (inner ℝ (u j) x * inner ℝ (u i) y) := by
  simp only [kernelOp, sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply,
    sum_inner, inner_smul_left, RCLike.conj_to_real]

lemma isSymm_kernelOp (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) : IsSymm (kernelOp β α u T) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_kernelOp_apply, real_inner_comm (kernelOp β α u T y) x, inner_kernelOp_apply,
    sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [histKernel_comm β T j i]; ring

/-- Operator form of `eq:geometry_kernel`: `Σ_T = U_T K_T U_Tᵀ`. -/
theorem geometry_kernel {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    histCov β (online w₀ α u) T = kernelOp β α u T := by
  have hS : IsSymm (histCov β (online w₀ α u) T - kernelOp β α u T) :=
    isSymm_sub (isSymm_histCov _ _ _) (isSymm_kernelOp _ _ _ _)
  have h0 := (LinearMap.IsSymmetric.inner_map_self_eq_zero hS).mp (by
    intro x
    simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, inner_sub_left]
    rw [real_inner_comm, inner_histCov_kernel hβ, inner_kernelOp_apply, sub_eq_zero]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [real_inner_comm x (u i), real_inner_comm x (u j)]; ring)
  rw [← sub_eq_zero]
  exact ContinuousLinearMap.coe_injective (by simpa using h0)

/-- The lower triangular factor `R = B_T^{-1}`, restricted to `0 ≤ i, j < T`. -/
def lowerFactor (β : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then Real.sqrt (retProd β j i) * Real.sqrt (1 - β i) / Real.sqrt (1 - β j) else 0

lemma lowerFactor_diag {β : ℕ → ℝ} (hβ1 : ∀ t, β t < 1) (i : ℕ) :
    lowerFactor β i i = 1 := by
  have h := Real.sqrt_pos.2 (sub_pos.mpr (hβ1 i))
  simp [lowerFactor, h.ne']

lemma lowerFactor_mul {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    lowerFactor β k i * lowerFactor β k j =
      (Real.sqrt (retProd β i j) / (Real.sqrt (1 - β i) * Real.sqrt (1 - β j)))
        * ((1 - β k) * retProd β j k) := by
  have hi := (Real.sqrt_pos.2 (sub_pos.mpr (hβ1 i))).ne'
  have hj := (Real.sqrt_pos.2 (sub_pos.mpr (hβ1 j))).ne'
  rw [lowerFactor, if_pos (hij.trans hjk), lowerFactor, if_pos hjk,
    ← retProd_mul β hij hjk, Real.sqrt_mul (retProd_nonneg (fun t => (hβ0 t).le) i j)]
  have hk : Real.sqrt (1 - β k) ^ 2 = 1 - β k := Real.sq_sqrt (sub_nonneg.mpr (hβ1 k).le)
  have hp : Real.sqrt (retProd β j k) ^ 2 = retProd β j k :=
    Real.sq_sqrt (retProd_nonneg (fun t => (hβ0 t).le) j k)
  calc _ = (Real.sqrt (retProd β i j) / (Real.sqrt (1 - β i) * Real.sqrt (1 - β j)))
            * (Real.sqrt (1 - β k) ^ 2 * Real.sqrt (retProd β j k) ^ 2) := by field_simp [hi, hj]
    _ = _ := by rw [hk, hp]

lemma normKernel_ordered {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {T i j : ℕ} (hij : i ≤ j) (hjT : j ≤ T) :
    normKernel β T i j = Real.sqrt (retProd β i j) * (1 - retProd β j T) /
      (Real.sqrt (1 - β i) * Real.sqrt (1 - β j)) := by
  have hp : ∀ s t, 0 ≤ retProd β s t := retProd_nonneg (fun t => (hβ0 t).le)
  have hi : 0 < Real.sqrt (1 - β i) := Real.sqrt_pos.2 (sub_pos.mpr (hβ1 i))
  have hj : 0 < Real.sqrt (1 - β j) := Real.sqrt_pos.2 (sub_pos.mpr (hβ1 j))
  have hP : 0 < Real.sqrt (retProd β i j) := Real.sqrt_pos.2 (retProd_pos hβ0 _ _)
  have hQ : 0 < Real.sqrt (retProd β j T) := Real.sqrt_pos.2 (retProd_pos hβ0 _ _)
  unfold normKernel histKernel
  rw [min_eq_left hij, max_eq_right hij, ← retProd_mul β hij hjT]
  rw [Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr (hβ1 i).le) (mul_nonneg (hp i j) (hp j T))),
    Real.sqrt_mul (sub_nonneg.mpr (hβ1 i).le), Real.sqrt_mul (hp i j),
    Real.sqrt_mul (sub_nonneg.mpr (hβ1 j).le)]
  have hprod : retProd β i j * retProd β j T
      = Real.sqrt (retProd β i j) ^ 2 * Real.sqrt (retProd β j T) ^ 2 := by
    rw [Real.sq_sqrt (hp i j), Real.sq_sqrt (hp j T)]
  rw [hprod]
  field_simp [hi.ne', hj.ne', hP.ne', hQ.ne']

/-- C.1, exact Gram factorization entrywise: `M_T = Rᵀ R`. -/
theorem normKernel_gram_ordered {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {T i j : ℕ} (hij : i ≤ j) (hjT : j < T) :
    normKernel β T i j = ∑ k ∈ range T, lowerFactor β k i * lowerFactor β k j := by
  have hs : (∑ k ∈ Ico j T, lowerFactor β k i * lowerFactor β k j) =
      ∑ k ∈ range T, lowerFactor β k i * lowerFactor β k j := by
    refine sum_subset (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) ?_
    intro k hk hnot
    have hkj : ¬ j ≤ k := by
      intro h; exact hnot (mem_Ico.mpr ⟨h, mem_range.mp hk⟩)
    simp [lowerFactor, hkj]
  rw [← hs, normKernel_ordered hβ0 hβ1 hij hjT.le]
  rw [show (∑ k ∈ Ico j T, lowerFactor β k i * lowerFactor β k j) =
      (Real.sqrt (retProd β i j) / (Real.sqrt (1 - β i) * Real.sqrt (1 - β j)))
        * ∑ k ∈ Ico j T, (1 - β k) * retProd β j k by
        rw [mul_sum]
        exact sum_congr rfl fun k hk => lowerFactor_mul hβ0 hβ1 hij (mem_Ico.mp hk).1,
      retProd_telescope β j T hjT.le]
  ring

lemma normKernel_comm (β : ℕ → ℝ) (T i j : ℕ) : normKernel β T i j = normKernel β T j i := by
  unfold normKernel
  rw [histKernel_comm β T i j]
  have h : (1 - β i) * retProd β i T * ((1 - β j) * retProd β j T)
      = (1 - β j) * retProd β j T * ((1 - β i) * retProd β i T) := by ring
  rw [h]

theorem normKernel_gram {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {T i j : ℕ} (hi : i < T) (hj : j < T) :
    normKernel β T i j = ∑ k ∈ range T, lowerFactor β k i * lowerFactor β k j := by
  rcases le_total i j with h | h
  · exact normKernel_gram_ordered hβ0 hβ1 h hj
  · rw [normKernel_comm β T i j, normKernel_gram_ordered hβ0 hβ1 h hi]
    exact sum_congr rfl fun k _ => mul_comm _ _

lemma varrho_succ_eq {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (i : ℕ) :
    varrho β (i + 1) = Real.sqrt (β i) * Real.sqrt (1 - β (i + 1)) / Real.sqrt (1 - β i) := by
  unfold varrho
  rw [Nat.add_sub_cancel, Real.sqrt_div (mul_nonneg (hβ0 i).le (sub_nonneg.mpr (hβ1 (i + 1)).le)),
    Real.sqrt_mul (hβ0 i).le]

lemma lowerFactor_step {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {i j : ℕ} (hji : j ≤ i) :
    lowerFactor β (i + 1) j = varrho β (i + 1) * lowerFactor β i j := by
  rw [lowerFactor, if_pos (hji.trans (Nat.le_succ i)), lowerFactor, if_pos hji,
    retProd_succ_right β hji, Real.sqrt_mul (retProd_nonneg (fun t => (hβ0 t).le) j i),
    varrho_succ_eq hβ0 hβ1]
  field_simp [(Real.sqrt_pos.2 (sub_pos.mpr (hβ1 i))).ne',
    (Real.sqrt_pos.2 (sub_pos.mpr (hβ1 j))).ne']

/-- Entrywise left inverse: `B R = I`, including the zero entries above the diagonal. -/
theorem lowerFactor_bidiagonal_action {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (i j : ℕ) :
    lowerFactor β (i + 1) j - varrho β (i + 1) * lowerFactor β i j = if i + 1 = j then 1 else 0 := by
  by_cases h : j ≤ i
  · rw [lowerFactor_step hβ0 hβ1 h, sub_self, if_neg (by omega)]
  · by_cases he : i + 1 = j
    · subst j
      rw [lowerFactor_diag hβ1]
      simp [lowerFactor, h]
    · have h' : ¬ j ≤ i + 1 := by omega
      simp [lowerFactor, h, h', he]

end

end EMA
