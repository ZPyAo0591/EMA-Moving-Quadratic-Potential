/-
The historical kernel `(K_T)_{ij} = β^{T-min(i,j)} (1 - β^{T-max(i,j)})` (appendix C,
`eq:geometry_kernel`), together with supporting identities for `thm:geometry_energy`:

* `histKernel_succ` : `K_{T+1}(i,j) = β K_T(i,j) + (1-β)/β · β^{T+1-i} β^{T+1-j}` (`i, j ≤ T`).
* `kernel_quadratic` : the triangular representation
  `aᵀ K_T a = (1-β)/β ∑_{s=1}^T β^{T-s} (∑_{i<s} β^{s-i} a_i)²` (`β ≠ 0`).
* `kernel_posDef` : `K_T ≻ 0` on `ℝ^T` (`0 < β < 1`).
* `inner_histCov_kernel`, `geometry_kernel` : `Σ_T = U_T K_T U_Tᵀ
  = ∑_{i,j<T} α_i α_j (K_T)_{ij} u_i u_jᵀ` (quadratic-form and operator forms).
-/
import EMA.Geometry.HistoricalCovariance
import EMA.Geometry.DirectionalEnergy

namespace EMA

open Finset

noncomputable section

lemma histKernel_comm (β : ℝ) (T i j : ℕ) : histKernel β T i j = histKernel β T j i := by
  simp [histKernel, min_comm, max_comm]

lemma histKernel_self_right (β : ℝ) (T j : ℕ) (hj : j ≤ T) : histKernel β T T j = 0 := by
  simp [histKernel, max_eq_left hj]

lemma histKernel_succ {β : ℝ} (hβ : β ≠ 0) {T i j : ℕ} (hi : i ≤ T) (hj : j ≤ T) :
    histKernel β (T + 1) i j
      = β * histKernel β T i j + (1 - β) / β * (β ^ (T + 1 - i) * β ^ (T + 1 - j)) := by
  unfold histKernel
  have hp : β ^ (T + 1 - i) * β ^ (T + 1 - j)
      = β ^ (T - min i j) * β ^ (T - max i j) * β ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]; omega
    · rw [min_eq_right h, max_eq_left h]; omega
  have hm : T + 1 - min i j = (T - min i j) + 1 := by
    have := min_le_left i j; omega
  have hM : T + 1 - max i j = (T - max i j) + 1 := by
    have := max_le hi hj; omega
  rw [hp, hm, hM, pow_succ, pow_succ]
  field_simp
  ring

/-- Triangular representation of `aᵀ K_T a` (`β ≠ 0`). -/
theorem kernel_quadratic {β : ℝ} (hβ : β ≠ 0) (a : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j)
      = ((1 - β) / β) * ∑ s ∈ Icc 1 T, β ^ (T - s) * (∑ i ∈ range s, β ^ (s - i) * a i) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    set L := ∑ i ∈ range (T + 1), β ^ (T + 1 - i) * a i
    -- right-hand side
    have hR : ∑ s ∈ Icc 1 (T + 1), β ^ (T + 1 - s) * (∑ i ∈ range s, β ^ (s - i) * a i) ^ 2
        = β * ∑ s ∈ Icc 1 T, β ^ (T - s) * (∑ i ∈ range s, β ^ (s - i) * a i) ^ 2 + L ^ 2 := by
      rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [show T + 1 - s = (T - s) + 1 by have := (mem_Icc.mp hs).2; omega, pow_succ]; ring
    -- left-hand side
    have hK : ∀ i ∈ range (T + 1), ∀ j ∈ range (T + 1),
        histKernel β (T + 1) i j * (a i * a j)
          = β * (histKernel β T i j * (a i * a j))
            + (1 - β) / β * ((β ^ (T + 1 - i) * a i) * (β ^ (T + 1 - j) * a j)) := by
      intro i hi j hj
      rw [histKernel_succ hβ (Nat.lt_succ_iff.mp (mem_range.mp hi))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      ring
    have hL2 : L ^ 2 = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
        (β ^ (T + 1 - i) * a i) * (β ^ (T + 1 - j) * a j) := by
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
        = β * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), histKernel β T i j * (a i * a j)
          + (1 - β) / β * L ^ 2 := by
          rw [hL2, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j hj => hK i hi j hj
      _ = _ := by rw [hB, ih, hR]; ring

/-- `K_T ≻ 0`: `aᵀK_Ta ≥ 0`, with equality only if `a_i = 0` for all `i < T` (`0 < β < 1`). -/
theorem kernel_posDef {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℕ → ℝ) (T : ℕ) :
    0 ≤ ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j) ∧
      (∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j) = 0 →
        ∀ i < T, a i = 0) := by
  rw [kernel_quadratic hβ0.ne']
  have hc : 0 < (1 - β) / β := div_pos (by linarith) hβ0
  refine ⟨mul_nonneg hc.le (sum_nonneg fun _ _ => by positivity), fun h0 => ?_⟩
  have h1 := (mul_eq_zero.mp h0).resolve_left hc.ne'
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h1
  set L := fun s => ∑ i ∈ range s, β ^ (s - i) * a i
  have hL : ∀ s, 1 ≤ s → s ≤ T → L s = 0 := by
    intro s h1s hsT
    have := h1 s (mem_Icc.mpr ⟨h1s, hsT⟩)
    have hp : β ^ (T - s) ≠ 0 := pow_ne_zero _ hβ0.ne'
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hp)
  have hstep : ∀ s, L (s + 1) = β * (L s + a s) := by
    intro s
    simp only [L]
    have hs : ∑ i ∈ range s, β ^ (s + 1 - i) * a i = β * ∑ i ∈ range s, β ^ (s - i) * a i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show s + 1 - i = (s - i) + 1 by have := mem_range.mp hi; omega, pow_succ]; ring
    rw [sum_range_succ, Nat.add_sub_cancel_left, pow_one, hs]; ring
  intro i hi
  have hLi : L i = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [L]
    · exact hL i hpos hi.le
  have := hstep i
  rw [hL (i + 1) (by omega) (by omega), hLi, zero_add] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hβ0.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic form of `eq:geometry_kernel`:
`vᵀ Σ_T v = ∑_{i,j<T} (K_T)_{ij} α_i⟪v,u_i⟫ α_j⟪v,u_j⟫` (`β ≠ 0`). -/
theorem inner_histCov_kernel {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ)
    (v : E) :
    inner ℝ v (histCov β (online w₀ α u) T v)
      = ∑ i ∈ range T, ∑ j ∈ range T,
          histKernel β T i j * ((α i * inner ℝ v (u i)) * (α j * inner ℝ v (u j))) := by
  rw [kernel_quadratic hβ, inner_histCov_lag hβ]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [lag_online_eq, inner_sum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]; ring

/-- `U_T K_T U_Tᵀ = ∑_{i,j<T} α_i α_j (K_T)_{ij} u_i u_jᵀ` as an operator. -/
def kernelOp (β : ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ range T, ∑ j ∈ range T,
    (α i * α j * histKernel β T i j) • InnerProductSpace.rankOne ℝ (u i) (u j)

lemma inner_kernelOp_apply (β : ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (x y : E) :
    inner ℝ (kernelOp β α u T x) y
      = ∑ i ∈ range T, ∑ j ∈ range T,
          α i * α j * histKernel β T i j * (inner ℝ (u j) x * inner ℝ (u i) y) := by
  simp only [kernelOp, sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply,
    sum_inner, inner_smul_left, RCLike.conj_to_real]

lemma isSymm_kernelOp (β : ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) : IsSymm (kernelOp β α u T) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_kernelOp_apply, real_inner_comm (kernelOp β α u T y) x, inner_kernelOp_apply,
    sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [histKernel_comm β T j i]; ring

/-- **`eq:geometry_kernel`** (operator form): `Σ_T = U_T K_T U_Tᵀ` (`β ≠ 0`). -/
theorem geometry_kernel {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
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

end

end EMA
