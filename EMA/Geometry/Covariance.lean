/-
Historical covariance, update energy and historical kernel (appendices A, C).

* `outer x = x xᵀ` is `InnerProductSpace.rankOne ℝ x x : E →L[ℝ] E`, i.e. `v ↦ ⟪x, v⟫ x`.
  For `E = EuclideanSpace ℝ (Fin d)` its matrix is `Matrix.vecMulVec x x`
  (Mathlib: `InnerProductSpace.toMatrix_rankOne`).
* `histCov β w T = Σ_T = ∑_{t=0}^T q_{T,t} (w_t - w̃_T)(w_t - w̃_T)ᵀ` (`eq:historical_covariance`).
* `updateEnergy β α u T = E_T = (1-β) ∑_{t<T} α_t² β^{T-t} u_t u_tᵀ` (appendix C).
* `histKernel β T i j = (K_T)_{ij} = β^{T - min(i,j)} (1 - β^{T - max(i,j)})`, `0 ≤ i,j < T`.

The positive-semidefinite order `⪯` of the paper is Mathlib's Loewner order on
`E →L[ℝ] E` (`ContinuousLinearMap.le_def : f ≤ g ↔ (g - f).IsPositive`).
-/
import EMA.Foundations.Potential

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Outer product `x xᵀ` as a rank-one operator. -/
def outer (x : E) : E →L[ℝ] E := InnerProductSpace.rankOne ℝ x x

lemma outer_apply (x v : E) : outer x v = inner ℝ x v • x := rfl

/-- Historical covariance `Σ_T`. -/
def histCov (β : ℝ) (w : ℕ → E) (T : ℕ) : E →L[ℝ] E :=
  ∑ t ∈ range (T + 1), weight β T t • outer (w t - ema β w T)

/-- Update energy `E_T`. -/
def updateEnergy (β : ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) : E →L[ℝ] E :=
  (1 - β) • ∑ t ∈ range T, (α t ^ 2 * β ^ (T - t)) • outer (u t)

/-- Historical kernel `(K_T)_{ij}` for `0 ≤ i, j < T`. -/
def histKernel (β : ℝ) (T i j : ℕ) : ℝ :=
  β ^ (T - min i j) * (1 - β ^ (T - max i j))

/-- Quadratic form of `Σ_T` at `v`: `vᵀ Σ_T v = ∑ q_{T,t} ⟪v, w_t - w̃_T⟫²`. -/
lemma inner_histCov_apply (β : ℝ) (w : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (histCov β w T v)
      = ∑ t ∈ range (T + 1), weight β T t * inner ℝ v (w t - ema β w T) ^ 2 := by
  simp only [histCov, sum_apply, smul_apply,
    outer_apply, inner_sum, inner_smul_right, real_inner_comm v]
  refine sum_congr rfl fun t _ => ?_
  ring

end

end EMA
