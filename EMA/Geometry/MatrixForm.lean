/-
Matrix forms on `ℝ^d = EuclideanSpace ℝ (Fin d)` for appendices B and C under a general
deterministic schedule `β : ℕ → ℝ`.

* `opMat A`, `le_iff_posSemidef`
* `histCovMat`, `updateEnergyMat`, `histCovMat_eq`, `updateEnergyMat_eq`
* `kernelMat`, `updMat`, `geometry_kernel_matrix`, `kernelMat_posDef`, `geometry_tracking_matrix`
* `normKernelMat`, `lowerFactorMat`, `normKernelMat_gram`
-/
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

/-- The Loewner order of operators on `ℝ^d` is the positive semidefinite order of their matrices. -/
theorem le_iff_posSemidef (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    A ≤ B ↔ (opMat B - opMat A).PosSemidef := by
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    ← Matrix.isPositive_toEuclideanLin_iff, ← opMat_sub, opMat, LinearEquiv.apply_symm_apply]

/-- `Σ_T ∈ ℝ^{d×d}`, `∑_{t=0}^T q_{T,t} (w_t - w̃_T)(w_t - w̃_T)ᵀ`. -/
def histCovMat (β : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ t ∈ range (T + 1),
    weight β T t • Matrix.vecMulVec (⇑(w t - ema β w T)) (⇑(w t - ema β w T))

/-- `E_T ∈ ℝ^{d×d}`, `∑_{t=0}^{T-1} α_t² (1 - β_t) β_{t:T} u_t u_tᵀ`. -/
def updateEnergyMat (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ t ∈ range T, (α t ^ 2 * (1 - β t) * retProd β t T) • Matrix.vecMulVec (⇑(u t)) (⇑(u t))

lemma histCovMat_eq (β : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCovMat β w T = opMat (histCov β w T) := by
  simp only [histCovMat, histCov, opMat_sum, opMat_smul, opMat_outer]

lemma updateEnergyMat_eq (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    updateEnergyMat β α u T = opMat (updateEnergy β α u T) := by
  simp only [updateEnergyMat, updateEnergy, opMat_sum, opMat_smul, opMat_outer]

lemma smul_energy_le_iff (β : ℕ → ℝ) (c : ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    c • updateEnergy β α u T ≤ histCov β w T ↔
      (histCovMat β w T - c • updateEnergyMat β α u T).PosSemidef := by
  rw [le_iff_posSemidef, opMat_smul, histCovMat_eq, updateEnergyMat_eq]

lemma le_smul_energy_iff (β : ℕ → ℝ) (c : ℝ) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCov β w T ≤ c • updateEnergy β α u T ↔
      (c • updateEnergyMat β α u T - histCovMat β w T).PosSemidef := by
  rw [le_iff_posSemidef, opMat_smul, histCovMat_eq, updateEnergyMat_eq]

/-- Historical kernel matrix `K_T ∈ ℝ^{T×T}`. -/
def kernelMat (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j => histKernel β T i j

/-- `U_T = [α_0 u_0, …, α_{T-1} u_{T-1}] ∈ ℝ^{d×T}`. -/
def updMat (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : Matrix (Fin d) (Fin T) ℝ :=
  Matrix.of fun a j => α j * u j a

/-- **`eq:geometry_kernel`, matrix form**: `Σ_T = U_T K_T U_Tᵀ` (`β_t ≠ 0`, every `T`). -/
theorem geometry_kernel_matrix {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : EuclideanSpace ℝ (Fin d))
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

/-- **`K_T ≻ 0`** as a matrix statement (`β_t ∈ (0, 1)`, every `T`). -/
theorem kernelMat_posDef {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (T : ℕ) :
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
`Σ_T = ∑_{t<T} ((1 - β_t) / β_t) β_{t+1:T} (w̃_{t+1} - w_{t+1})(w̃_{t+1} - w_{t+1})ᵀ`. -/
theorem geometry_tracking_matrix {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCovMat β w T = ∑ t ∈ range T,
      lagWeight β T t • Matrix.vecMulVec (⇑(lag β w (t + 1))) (⇑(lag β w (t + 1))) := by
  rw [histCovMat_eq, geometry_tracking hβ w T]
  simp only [opMat_sum, opMat_smul, opMat_outer]

/-- The normalized kernel matrix `M_T` and its explicit lower triangular Gram factor `R_T`. -/
def normKernelMat (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => normKernel β T i j

def lowerFactorMat (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => lowerFactor β i j

theorem normKernelMat_gram {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (T : ℕ) :
    normKernelMat β T = (lowerFactorMat β T)ᵀ * lowerFactorMat β T := by
  ext i j
  simp only [normKernelMat, Matrix.mul_apply, Matrix.transpose_apply, lowerFactorMat]
  rw [Fin.sum_univ_eq_sum_range (fun k => lowerFactor β k i * lowerFactor β k j) T]
  exact normKernel_gram hβ0 hβ1 i.isLt j.isLt

end

end EMA
