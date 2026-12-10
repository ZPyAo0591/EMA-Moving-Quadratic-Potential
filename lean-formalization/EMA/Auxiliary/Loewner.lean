/-
Loewner order helpers for symmetric operators on a real inner product space.

The paper's `A ⪯ B` is Mathlib's Loewner order on `E →L[ℝ] E`
(`ContinuousLinearMap.le_def : A ≤ B ↔ (B - A).IsPositive`, no completeness needed).
For symmetric `A`, `B` it is equivalent to `∀ v, vᵀ A v ≤ vᵀ B v` (`loewner_le_iff`).

* `isSymm_outer`, `isSymm_smul`, `isSymm_add`, `isSymm_sub`, `isSymm_sum` : symmetry closure.
* `trace_comp_outer` : `tr(H x xᵀ) = xᵀ H x`.
* `psd_inner_eq_zero_iff` : for `H ⪰ 0`, `xᵀ H x = 0 ↔ H x = 0`.
-/
import EMA.Geometry.Covariance

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetry of a continuous operator (as a linear map). -/
abbrev IsSymm (A : E →L[ℝ] E) : Prop := (A : E →ₗ[ℝ] E).IsSymmetric

lemma isSymm_outer (x : E) : IsSymm (outer x) :=
  InnerProductSpace.isSymmetric_rankOne_self x

lemma isSymm_smul (c : ℝ) {A : E →L[ℝ] E} (hA : IsSymm A) : IsSymm (c • A) := by
  unfold IsSymm
  rw [ContinuousLinearMap.toLinearMap_smul]
  exact hA.smul (by simp)

lemma isSymm_add {A B : E →L[ℝ] E} (hA : IsSymm A) (hB : IsSymm B) : IsSymm (A + B) := by
  unfold IsSymm
  rw [ContinuousLinearMap.toLinearMap_add]
  exact hA.add hB

lemma isSymm_sub {A B : E →L[ℝ] E} (hA : IsSymm A) (hB : IsSymm B) : IsSymm (A - B) := by
  unfold IsSymm
  rw [ContinuousLinearMap.toLinearMap_sub]
  exact hA.sub hB

lemma isSymm_sum {ι : Type*} (s : Finset ι) (A : ι → E →L[ℝ] E) (hA : ∀ i ∈ s, IsSymm (A i)) :
    IsSymm (∑ i ∈ s, A i) := by
  unfold IsSymm
  rw [ContinuousLinearMap.toLinearMap_sum]
  exact LinearMap.isSymmetric_sum s hA

lemma isSymm_sum_smul_outer {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → E) :
    IsSymm (∑ i ∈ s, c i • outer (x i)) :=
  isSymm_sum s _ fun _ _ => isSymm_smul _ (isSymm_outer _)

/-- Loewner order of symmetric operators through quadratic forms. -/
theorem loewner_le_iff {A B : E →L[ℝ] E} (hA : IsSymm A) (hB : IsSymm B) :
    A ≤ B ↔ ∀ v, inner ℝ v (A v) ≤ inner ℝ v (B v) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  constructor
  · rintro ⟨_, h⟩ v
    have := h v
    simp only [_root_.sub_apply, inner_sub_left] at this
    rw [real_inner_comm v (A v), real_inner_comm v (B v)] at this
    linarith
  · intro h
    refine ⟨isSymm_sub hB hA, fun v => ?_⟩
    have := h v
    simp only [_root_.sub_apply, inner_sub_left]
    rw [real_inner_comm v (A v), real_inner_comm v (B v)]
    linarith

@[simp] lemma inner_outer_self (x v : E) : inner ℝ v (outer x v) = inner ℝ v x ^ 2 := by
  rw [outer_apply, inner_smul_right, real_inner_comm x v]; ring

lemma outer_smul (c : ℝ) (x : E) : outer (c • x) = (c ^ 2) • outer x := by
  ext v
  simp only [outer_apply, _root_.smul_apply, inner_smul_left, smul_smul,
    RCLike.conj_to_real]
  congr 1; ring

lemma outer_neg (x : E) : outer (-x) = outer x := by
  rw [show -x = (-1 : ℝ) • x by simp, outer_smul]; simp

/-- `tr(H x xᵀ) = xᵀ H x`. -/
theorem trace_comp_outer [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (x : E) :
    LinearMap.trace ℝ E ((H ∘L outer x : E →L[ℝ] E) : E →ₗ[ℝ] E) = inner ℝ x (H x) := by
  unfold outer
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.trace_rankOne]

/-- For `H ⪰ 0` (symmetric, `xᵀHx ≥ 0`): `xᵀ H x = 0 ↔ H x = 0`. -/
theorem psd_inner_eq_zero_iff {H : E →L[ℝ] E} (hH : IsSymm H)
    (hpos : ∀ x, 0 ≤ inner ℝ x (H x)) (x : E) :
    inner ℝ x (H x) = 0 ↔ H x = 0 := by
  constructor
  · intro h0
    -- 0 ≤ (x + r y)ᵀ H (x + r y) = 2 r yᵀHx + r² yᵀHy for all r, so yᵀHx = 0
    have hsym : ∀ a b : E, inner ℝ a (H b) = inner ℝ b (H a) := by
      intro a b
      have := hH b a
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, real_inner_comm]
    have key : ∀ y : E, inner ℝ y (H x) = 0 := by
      intro y
      have hq : ∀ r : ℝ, 0 ≤ inner ℝ y (H y) * (r * r) + 2 * inner ℝ y (H x) * r + 0 := by
        intro r
        have := hpos (x + r • y)
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real] at this
        rw [h0, hsym x y] at this
        nlinarith [this]
      have hd := discrim_le_zero hq
      unfold discrim at hd
      nlinarith [sq_nonneg (inner ℝ y (H x))]
    have := key (H x)
    exact inner_self_eq_zero.mp this
  · intro h; rw [h, inner_zero_right]

end

end EMA
