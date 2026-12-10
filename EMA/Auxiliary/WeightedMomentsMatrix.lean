/-
Matrix form of `lem:weighted_covariance` on `ℝ^d = EuclideanSpace ℝ (Fin d)`:
outer products are `Matrix.vecMulVec x x = x xᵀ`, exactly as in the paper.
Obtained from the operator form via Mathlib's `InnerProductSpace.symm_toEuclideanLin_rankOne`.
-/
import EMA.Auxiliary.WeightedMoments

namespace EMA

open Finset

variable {d : ℕ} {ι : Type*}

private lemma vecMulVec_eq_outer (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMulVec (⇑y) (⇑y)
      = Matrix.toEuclideanLin.symm (outer y).toLinearMap := by
  rw [outer, InnerProductSpace.symm_toEuclideanLin_rankOne, star_trivial]

/-- **`lem:weighted_covariance`**, literal matrix form on `ℝ^d`: for weights summing to one
and every `z ∈ ℝ^d`, `∑ p_i (x_i - z)(x_i - z)ᵀ - (x̄ - z)(x̄ - z)ᵀ = ∑ p_i (x_i - x̄)(x_i - x̄)ᵀ
= ½ ∑_{i,j} p_i p_j (x_i - x_j)(x_i - x_j)ᵀ`. -/
theorem weighted_covariance_matrix (s : Finset ι) (p : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (hp : ∑ i ∈ s, p i = 1) (z : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, p i • Matrix.vecMulVec (⇑(x i - z)) (⇑(x i - z))
        - Matrix.vecMulVec (⇑((∑ i ∈ s, p i • x i) - z)) (⇑((∑ i ∈ s, p i • x i) - z))
      = ∑ i ∈ s, p i • Matrix.vecMulVec (⇑(x i - ∑ j ∈ s, p j • x j))
          (⇑(x i - ∑ j ∈ s, p j • x j))) ∧
    (∑ i ∈ s, p i • Matrix.vecMulVec (⇑(x i - ∑ j ∈ s, p j • x j))
          (⇑(x i - ∑ j ∈ s, p j • x j))
      = (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s,
          (p i * p j) • Matrix.vecMulVec (⇑(x i - x j)) (⇑(x i - x j))) := by
  obtain ⟨h1, h2⟩ := weighted_covariance s p x hp z
  have c1 := congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
    Matrix.toEuclideanLin.symm A.toLinearMap) h1
  have c2 := congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
    Matrix.toEuclideanLin.symm A.toLinearMap) h2
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_sum, map_smul, ← vecMulVec_eq_outer] at c1 c2
  exact ⟨c1, c2⟩

end EMA
