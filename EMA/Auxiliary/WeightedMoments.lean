/-
Weighted second-moment identities (appendix E, `lem:weighted_covariance`), operator form.

For a finite index set `s`, weights `p` with `∑ p = 1` and points `x_i` in a real inner product
space, with `x̄ = ∑ p_i x_i`:
* `weighted_parallel_axis` : `∑ p_i (x_i - z)(x_i - z)ᵀ - (x̄ - z)(x̄ - z)ᵀ = ∑ p_i (x_i - x̄)(x_i - x̄)ᵀ`
* `weighted_pairwise`      : `∑ p_i (x_i - x̄)(x_i - x̄)ᵀ = ½ ∑_{i,j} p_i p_j (x_i - x_j)(x_i - x_j)ᵀ`
The identities hold for signed real weights summing to one.
-/
import EMA.Geometry.Covariance

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bilinear outer product `a bᵀ` (`v ↦ ⟪b, v⟫ a`). -/
private def outer2 (a b : E) : E →L[ℝ] E := InnerProductSpace.rankOne ℝ a b

private lemma outer2_apply (a b v : E) : outer2 a b v = inner ℝ b v • a := rfl

private lemma outer_eq (a : E) : outer a = outer2 a a := rfl

private lemma outer2_sub_left (a b c : E) : outer2 (a - b) c = outer2 a c - outer2 b c := by
  ext v; simp [outer2_apply, smul_sub]

private lemma outer2_sub_right (a b c : E) : outer2 a (b - c) = outer2 a b - outer2 a c := by
  ext v; simp [outer2_apply, inner_sub_left, sub_smul]

private lemma outer2_sum_left {ι : Type*} (s : Finset ι) (p : ι → ℝ) (x : ι → E) (c : E) :
    outer2 (∑ i ∈ s, p i • x i) c = ∑ i ∈ s, p i • outer2 (x i) c := by
  ext v; simp [outer2_apply, smul_sum, smul_smul, mul_comm]

private lemma outer2_sum_right {ι : Type*} (s : Finset ι) (p : ι → ℝ) (x : ι → E) (c : E) :
    outer2 c (∑ i ∈ s, p i • x i) = ∑ i ∈ s, p i • outer2 c (x i) := by
  ext v; simp [outer2_apply, sum_inner, inner_smul_left, sum_smul, smul_smul]

private lemma outer_sub (a b : E) :
    outer (a - b) = outer a - outer2 a b - outer2 b a + outer b := by
  simp only [outer_eq, outer2_sub_left, outer2_sub_right]; abel

lemma outer_neg_sub (a b : E) : outer (a - b) = outer (b - a) := by
  rw [outer_sub, outer_sub]; abel

variable {ι : Type*} (s : Finset ι) (p : ι → ℝ) (x : ι → E)

/-- Centre-shift form: `∑ p_i (x_i - z)(x_i - z)ᵀ = ∑ p_i x_i x_iᵀ - x̄x̄ᵀ + (x̄ - z)(x̄ - z)ᵀ`. -/
lemma weighted_outer_shift (hp : ∑ i ∈ s, p i = 1) (z : E) :
    ∑ i ∈ s, p i • outer (x i - z)
      = ∑ i ∈ s, p i • outer (x i) - outer (∑ i ∈ s, p i • x i)
        + outer ((∑ i ∈ s, p i • x i) - z) := by
  have h1 : ∑ i ∈ s, p i • outer (x i - z)
      = ∑ i ∈ s, p i • outer (x i) - ∑ i ∈ s, p i • outer2 (x i) z
        - ∑ i ∈ s, p i • outer2 z (x i) + (∑ i ∈ s, p i) • outer z := by
    rw [sum_smul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [outer_sub]; simp only [smul_add, smul_sub]
  rw [h1, hp, one_smul, ← outer2_sum_left, ← outer2_sum_right, outer_sub (∑ i ∈ s, p i • x i) z,
    outer_eq (∑ i ∈ s, p i • x i), outer2_sum_left, outer2_sum_right s p x (∑ i ∈ s, p i • x i)]
  abel

@[simp] lemma outer_zero : outer (0 : E) = 0 := by
  ext v; simp [outer_apply]

/-- `eq:weighted_parallel_axis`. -/
theorem weighted_parallel_axis (hp : ∑ i ∈ s, p i = 1) (z : E) :
    ∑ i ∈ s, p i • outer (x i - z) - outer ((∑ i ∈ s, p i • x i) - z)
      = ∑ i ∈ s, p i • outer (x i - ∑ j ∈ s, p j • x j) := by
  rw [weighted_outer_shift s p x hp z, weighted_outer_shift s p x hp (∑ j ∈ s, p j • x j),
    sub_self, outer_zero]
  abel

/-- `eq:weighted_pairwise`. -/
theorem weighted_pairwise (hp : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i • outer (x i - ∑ j ∈ s, p j • x j)
      = (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s, (p i * p j) • outer (x i - x j) := by
  set M := ∑ i ∈ s, p i • outer (x i)
  set xb := ∑ j ∈ s, p j • x j
  have hc : ∑ i ∈ s, p i • outer (x i - xb) = M - outer xb := by
    rw [weighted_outer_shift s p x hp xb, sub_self, outer_zero, add_zero]
  have hrow : ∀ i ∈ s, ∑ j ∈ s, (p i * p j) • outer (x i - x j)
      = p i • (M - outer xb + outer (x i - xb)) := by
    intro i _
    have h := weighted_outer_shift s p x hp (x i)
    simp_rw [mul_smul, ← smul_sum]
    congr 1
    simp_rw [outer_neg_sub (x i)]
    exact h
  rw [sum_congr rfl hrow, hc]
  simp_rw [smul_add, sum_add_distrib, ← sum_smul, hp, one_smul, hc]
  rw [← two_smul ℝ (M - outer xb), smul_smul]
  norm_num

/-- **`lem:weighted_covariance`** (appendix E), both displayed identities, for every `z`.
Stated for a finite index set and real weights summing to one, in an arbitrary real inner
product space, with `x xᵀ` represented by `outer x = rankOne ℝ x x`. -/
theorem weighted_covariance (hp : ∑ i ∈ s, p i = 1) (z : E) :
    (∑ i ∈ s, p i • outer (x i - z) - outer ((∑ i ∈ s, p i • x i) - z)
      = ∑ i ∈ s, p i • outer (x i - ∑ j ∈ s, p j • x j)) ∧
    (∑ i ∈ s, p i • outer (x i - ∑ j ∈ s, p j • x j)
      = (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s, (p i * p j) • outer (x i - x j)) :=
  ⟨weighted_parallel_axis s p x hp z, weighted_pairwise s p x hp⟩

end

end EMA
