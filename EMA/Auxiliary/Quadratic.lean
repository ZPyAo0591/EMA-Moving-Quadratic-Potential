/-
Algebra and calculus of the quadratic potentials `quadPot H c z = ½ (z - c)ᵀ H (z - c)`.

The paper's "symmetric `H ∈ ℝ^{d×d}`" is the hypothesis `(H : E →ₗ[ℝ] E).IsSymmetric`
(`⟪H x, y⟫ = ⟪x, H y⟫`), which needs no completeness of `E`.

* `quadPot_comm`        : `quadPot H c z = quadPot H z c`.
* `quadPot_of_sub_eq`   : if `z - c = r • (z' - c')` then `quadPot H c z = r² quadPot H c' z'`.
* `quadPot_add_sub`     : `φ` with a shifted centre (`eq:potential_shift`, symmetric `H`).
* `weighted_quadPot_shift` : for weights summing to one and `x̄ = ∑ pᵢ xᵢ`,
  `∑ pᵢ quadPot H xᵢ z = ∑ pᵢ quadPot H xᵢ x̄ + quadPot H x̄ z` (symmetric `H`).
* `hasGradientAt_quadPot` : `∇_z quadPot H c z = H (z - c)` (symmetric `H`, complete `E`).
-/
import EMA.Foundations.Potential

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma quadPot_comm (H : E →L[ℝ] E) (c z : E) : quadPot H c z = quadPot H z c := by
  unfold quadPot
  rw [show c - z = -(z - c) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

lemma quadPot_self (H : E →L[ℝ] E) (c : E) : quadPot H c c = 0 := by
  simp [quadPot]

lemma quadPot_of_sub_eq (H : E →L[ℝ] E) {c z c' z' : E} {r : ℝ}
    (h : z - c = r • (z' - c')) : quadPot H c z = r ^ 2 * quadPot H c' z' := by
  unfold quadPot
  rw [h, map_smul, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

lemma quadPot_sub_eq (H : E →L[ℝ] E) (c z : E) : quadPot H c z = quadPot H 0 (z - c) := by
  simp [quadPot]

/-- Expansion `½(a+b)ᵀH(a+b) = ½aᵀHa + aᵀHb + ½bᵀHb` for symmetric `H`. -/
lemma inner_add_add_symm {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (a b : E) :
    inner ℝ (a + b) (H (a + b))
      = inner ℝ a (H a) + 2 * inner ℝ a (H b) + inner ℝ b (H b) := by
  have hs : inner ℝ b (H a) = inner ℝ a (H b) := by
    have := hH b a
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hs]
  ring

/-- `eq:potential_shift` in operator form: moving the centre from `c` to `c - δ`,
`quadPot H (c - δ) z - quadPot H c z = δᵀ H (z - c) + ½ δᵀ H δ` (symmetric `H`). -/
lemma quadPot_sub_center {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (c δ z : E) :
    quadPot H (c - δ) z - quadPot H c z
      = inner ℝ δ (H (z - c)) + (1 / 2) * inner ℝ δ (H δ) := by
  unfold quadPot
  rw [show z - (c - δ) = (z - c) + δ by abel, inner_add_add_symm hH]
  have hs : inner ℝ (z - c) (H δ) = inner ℝ δ (H (z - c)) := by
    have := hH δ (z - c)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, real_inner_comm]
  rw [hs]
  ring

/-- Weighted centre shift for quadratic potentials (the scalar form of
the EMA specialization of (E.1) behind `eq:quadratic_identity`). -/
theorem weighted_quadPot_shift {ι : Type*} (s : Finset ι) (p : ι → ℝ) (x : ι → E)
    (hp : ∑ i ∈ s, p i = 1) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (z : E) :
    ∑ i ∈ s, p i * quadPot H (x i) z
      = ∑ i ∈ s, p i * quadPot H (x i) (∑ j ∈ s, p j • x j)
        + quadPot H (∑ j ∈ s, p j • x j) z := by
  set xb := ∑ j ∈ s, p j • x j with hxb
  have key : ∀ i, quadPot H (x i) z
      = quadPot H (x i) xb + quadPot H xb z + inner ℝ (z - xb) (H (xb - x i)) := by
    intro i
    unfold quadPot
    rw [show z - x i = (z - xb) + (xb - x i) by abel, inner_add_add_symm hH]
    ring
  have hzero : ∑ i ∈ s, p i • (xb - x i) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, hxb, sub_self]
  have hcross : ∑ i ∈ s, p i * inner ℝ (z - xb) (H (xb - x i)) = 0 := by
    have : ∑ i ∈ s, p i * inner ℝ (z - xb) (H (xb - x i))
        = inner ℝ (z - xb) (H (∑ i ∈ s, p i • (xb - x i))) := by
      rw [map_sum, inner_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, inner_smul_right]
    rw [this, hzero, map_zero, inner_zero_right]
  simp_rw [key, mul_add, sum_add_distrib, hcross, ← sum_mul, hp, one_mul, add_zero]

/-- `∇_z ½ (z - c)ᵀ H (z - c) = H (z - c)` for symmetric `H`. -/
theorem hasGradientAt_quadPot [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (c x : E) :
    HasGradientAt (quadPot H c) (H (x - c)) x := by
  have h1 : HasFDerivAt (fun z : E => z - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have h2 : HasFDerivAt (fun z : E => H (z - c)) (H.comp (ContinuousLinearMap.id ℝ E)) x :=
    H.hasFDerivAt.comp x h1
  have h3 := (h1.inner ℝ h2).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.congr_fderiv (f := quadPot H c) h3 ?_
  ext v
  have hs := hH v (x - c)
  simp only [ContinuousLinearMap.coe_coe] at hs
  have hB : inner ℝ (x - c) (H v) = inner ℝ v (H (x - c)) := by rw [real_inner_comm, hs]
  simp
  rw [← map_sub, hB, real_inner_comm (H (x - c)) v]
  simp only [map_sub, inner_sub_left]
  ring

theorem gradient_quadPot [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (c x : E) :
    gradient (quadPot H c) x = H (x - c) :=
  (hasGradientAt_quadPot hH c x).gradient

lemma isSymmetric_id : ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y; rfl

end

end EMA
