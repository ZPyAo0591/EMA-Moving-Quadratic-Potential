/-
Literal matrix forms on `ℝ^d = EuclideanSpace ℝ (Fin d)` for appendix C.

The paper states `thm:geometry_energy` for `Σ_T, E_T ∈ ℝ^{d×d}` with `⪯` the positive
semidefinite order. The operator statements (`EMA.geometry_energy`) use Mathlib's Loewner order on
`E →L[ℝ] E`. This module transfers them to matrices:

* `opMat A` : the standard-basis matrix of an operator on `ℝ^d` (`Matrix.toEuclideanLin.symm`).
* `histCovMat`, `updateEnergyMat` : `Σ_T = ∑_{t=0}^T q_{T,t} (w_t - w̃_T)(w_t - w̃_T)ᵀ` and
  `E_T = (1-β) ∑_{t<T} α_t² β^{T-t} u_t u_tᵀ`, written literally with `Matrix.vecMulVec`;
  `histCovMat_eq`, `updateEnergyMat_eq` identify them with `opMat histCov`, `opMat updateEnergy`.
* `le_iff_posSemidef` : `A ≤ B ↔ (opMat B - opMat A).PosSemidef` (Mathlib's
  `Matrix.isPositive_toEuclideanLin_iff`).
* `geometry_energy_matrix` : **`thm:geometry_energy` in literal matrix form** (all clauses).
* `kernelMat`, `updMat` : `K_T ∈ ℝ^{T×T}`, `U_T = [α_0u_0, …, α_{T-1}u_{T-1}] ∈ ℝ^{d×T}`.
* `geometry_kernel_matrix` : `eq:geometry_kernel`, `Σ_T = U_T K_T U_Tᵀ` (`β ≠ 0`).
* `kernelMat_posDef` : `K_T ≻ 0` as `Matrix.PosDef` (`0 < β < 1`).
* `geometry_tracking_matrix` : `eq:geometry_tracking` in matrix form (`β ≠ 0`).
-/
import EMA.Geometry.GeometryEnergy
import EMA.Geometry.Kernel

namespace EMA

open Finset Real
open scoped Matrix

noncomputable section

variable {d : ℕ}

/-- Standard-basis matrix of an operator on `ℝ^d`. -/
def opMat (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

lemma opMat_sub (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    opMat (A - B) = opMat A - opMat B := by
  simp only [opMat, ContinuousLinearMap.toLinearMap_sub, map_sub]

lemma opMat_smul (c : ℝ) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    opMat (c • A) = c • opMat A := by
  simp only [opMat, ContinuousLinearMap.toLinearMap_smul, map_smul]

lemma opMat_sum {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    opMat (∑ i ∈ s, A i) = ∑ i ∈ s, opMat (A i) := by
  simp only [opMat, ContinuousLinearMap.toLinearMap_sum, map_sum]

lemma opMat_rankOne (x y : EuclideanSpace ℝ (Fin d)) :
    opMat (InnerProductSpace.rankOne ℝ x y) = Matrix.vecMulVec (⇑x) (⇑y) := by
  rw [opMat, InnerProductSpace.symm_toEuclideanLin_rankOne, star_trivial]

lemma opMat_outer (x : EuclideanSpace ℝ (Fin d)) :
    opMat (outer x) = Matrix.vecMulVec (⇑x) (⇑x) :=
  opMat_rankOne x x

/-- The Loewner order of operators on `ℝ^d` is the positive semidefinite order of their
matrices. -/
theorem le_iff_posSemidef (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    A ≤ B ↔ (opMat B - opMat A).PosSemidef := by
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    ← Matrix.isPositive_toEuclideanLin_iff, ← opMat_sub, opMat, LinearEquiv.apply_symm_apply]

/-- `Σ_T ∈ ℝ^{d×d}`, literally `∑_{t=0}^T q_{T,t} (w_t - w̃_T)(w_t - w̃_T)ᵀ`
(`eq:historical_covariance`). -/
def histCovMat (β : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ t ∈ range (T + 1),
    weight β T t • Matrix.vecMulVec (⇑(w t - ema β w T)) (⇑(w t - ema β w T))

/-- `E_T ∈ ℝ^{d×d}`, literally `(1-β) ∑_{t=0}^{T-1} α_t² β^{T-t} u_t u_tᵀ`. -/
def updateEnergyMat (β : ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - β) • ∑ t ∈ range T, (α t ^ 2 * β ^ (T - t)) • Matrix.vecMulVec (⇑(u t)) (⇑(u t))

lemma histCovMat_eq (β : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCovMat β w T = opMat (histCov β w T) := by
  simp only [histCovMat, histCov, opMat_sum, opMat_smul, opMat_outer]

lemma updateEnergyMat_eq (β : ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    updateEnergyMat β α u T = opMat (updateEnergy β α u T) := by
  simp only [updateEnergyMat, updateEnergy, opMat_sum, opMat_smul, opMat_outer]

/-- Loewner comparisons of `c • E_T` and `Σ_T` as matrix PSD statements. -/
lemma smul_energy_le_iff (β c : ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    c • updateEnergy β α u T ≤ histCov β w T ↔
      (histCovMat β w T - c • updateEnergyMat β α u T).PosSemidef := by
  rw [le_iff_posSemidef, opMat_smul, histCovMat_eq, updateEnergyMat_eq]

lemma le_smul_energy_iff (β c : ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCov β w T ≤ c • updateEnergy β α u T ↔
      (c • updateEnergyMat β α u T - histCovMat β w T).PosSemidef := by
  rw [le_iff_posSemidef, opMat_smul, histCovMat_eq, updateEnergyMat_eq]

/-- **`thm:geometry_energy`, literal matrix form** on `ℝ^d` with `d ≥ 1`. Here `Σ_T`, `E_T` are the
`d × d` matrices `histCovMat`, `updateEnergyMat`, and `A ⪯ B` is `(B - A).PosSemidef`; histories
are `online w₀ α u` with arbitrary real `α_t` and `u_t ∈ ℝ^d`, `0 < β < 1`, `T ≥ 1`, and
`‖·‖` is the Euclidean norm. Clauses are exactly those of `EMA.geometry_energy`:
(1)–(2) existence and uniqueness of `θ_T`, `θ'_T` in the stated intervals;
(3) `eq:geometry_spectral` for every history, and optimality of both constants among histories
with constant `α_t = α > 0` and `‖u_t‖ ≤ G` (`G > 0`);
(4) `eq:geometry_energy_bounds` for every history;
(5) the uniform constants are optimal over all `T' ≥ 1`. -/
theorem geometry_energy_matrix (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ}
    (hT : 1 ≤ T) :
    (∃! θ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) ∧
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0) ∧
    (∃! θ, θ ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) ∧
      sin ((T + 1) * θ) + √β * sin (T * θ) = 0) ∧
    (∀ θ θ' : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      θ' ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) →
      sin ((T + 1) * θ') + √β * sin (T * θ') = 0 →
      (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)),
        (histCovMat β (online w₀ α u) T
            - (1 + β + 2 * √β * cos θ')⁻¹ • updateEnergyMat β α u T).PosSemidef ∧
        ((1 + β - 2 * √β * cos θ)⁻¹ • updateEnergyMat β α u T
            - histCovMat β (online w₀ α u) T).PosSemidef) ∧
      (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α G : ℝ), 0 < α → 0 < G →
        (∃ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          (C • updateEnergyMat β (fun _ => α) u T
              - histCovMat β (online w₀ (fun _ => α) u) T).PosSemidef →
            (1 + β - 2 * √β * cos θ)⁻¹ ≤ C) ∧
        (∃ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          (histCovMat β (online w₀ (fun _ => α) u) T
              - C • updateEnergyMat β (fun _ => α) u T).PosSemidef →
            C ≤ (1 + β + 2 * √β * cos θ')⁻¹))) ∧
    (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)),
      (histCovMat β (online w₀ α u) T - ((1 + √β) ^ 2)⁻¹ • updateEnergyMat β α u T).PosSemidef ∧
      (((1 - √β) ^ 2)⁻¹ • updateEnergyMat β α u T - histCovMat β (online w₀ α u) T).PosSemidef) ∧
    (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α G : ℝ), 0 < α → 0 < G →
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) →
          (C • updateEnergyMat β (fun _ => α) u T'
            - histCovMat β (online w₀ (fun _ => α) u) T').PosSemidef) →
        ((1 - √β) ^ 2)⁻¹ ≤ C) ∧
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) →
          (histCovMat β (online w₀ (fun _ => α) u) T'
            - C • updateEnergyMat β (fun _ => α) u T').PosSemidef) →
        C ≤ ((1 + √β) ^ 2)⁻¹)) := by
  have : NeZero d := ⟨by omega⟩
  have h := geometry_energy (E := EuclideanSpace ℝ (Fin d)) hβ0 hβ1 hT
  simp only [smul_energy_le_iff, le_smul_energy_iff] at h
  exact h

/-- Historical kernel matrix `K_T ∈ ℝ^{T×T}`, `(K_T)_{ij} = β^{T-min(i,j)}(1-β^{T-max(i,j)})`. -/
def kernelMat (β : ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j => histKernel β T i j

/-- `U_T = [α_0 u_0, …, α_{T-1} u_{T-1}] ∈ ℝ^{d×T}` (column `j` is `α_j u_j`). -/
def updMat (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : Matrix (Fin d) (Fin T) ℝ :=
  Matrix.of fun a j => α j * u j a

/-- **`eq:geometry_kernel`, literal matrix form**: `Σ_T = U_T K_T U_Tᵀ` (`β ≠ 0`, every `T`). -/
theorem geometry_kernel_matrix {β : ℝ} (hβ : β ≠ 0) (w₀ : EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCovMat β (online w₀ α u) T = updMat α u T * kernelMat β T * (updMat α u T).transpose := by
  rw [histCovMat_eq, geometry_kernel hβ, kernelOp, opMat_sum]
  simp only [opMat_sum, opMat_smul, opMat_rankOne]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, updMat, kernelMat, Matrix.of_apply, sum_mul]
  simp only [Finset.sum_range]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **`K_T ≻ 0`** as a matrix statement (`0 < β < 1`, every `T`). -/
theorem kernelMat_posDef {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (T : ℕ) :
    (kernelMat β T).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, kernelMat, Matrix.of_apply, star_trivial]
    exact histKernel_comm β T j i
  · set a : ℕ → ℝ := fun i => if h : i < T then x ⟨i, h⟩ else 0 with ha
    have hxa : ∀ i : Fin T, x i = a i := fun i => by simp [ha, i.isLt]
    have hq : star x ⬝ᵥ (kernelMat β T *ᵥ x)
        = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (a i * a j) := by
      simp only [dotProduct, Matrix.mulVec, kernelMat, Matrix.of_apply, star_trivial,
        Pi.star_apply, mul_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j ∈ range T,
        histKernel β T i j * (a i * a j) : ℕ → ℝ) T]
      refine sum_congr rfl fun i _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => histKernel β T i j * (a i * a j) : ℕ → ℝ) T]
      refine sum_congr rfl fun j _ => ?_
      rw [hxa i, hxa j]; ring
    rw [hq]
    obtain ⟨h0, hz⟩ := kernel_posDef hβ0 hβ1 a T
    refine lt_of_le_of_ne h0 fun heq => hx ?_
    ext i
    rw [hxa i, hz heq.symm i i.isLt, Pi.zero_apply]

/-- **`eq:geometry_tracking`, matrix form**:
`Σ_T = (1-β)/β ∑_{t=1}^T β^{T-t} (w̃_t - w_t)(w̃_t - w_t)ᵀ` (`β ≠ 0`, every `T`). -/
theorem geometry_tracking_matrix {β : ℝ} (hβ : β ≠ 0) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    histCovMat β w T = ((1 - β) / β) • ∑ t ∈ Icc 1 T,
      β ^ (T - t) • Matrix.vecMulVec (⇑(lag β w t)) (⇑(lag β w t)) := by
  rw [histCovMat_eq, geometry_tracking hβ w T]
  simp only [opMat_smul, opMat_sum, opMat_outer]

end

end EMA
