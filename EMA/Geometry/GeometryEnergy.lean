/-
Sharp finite-time directional dispersion (`thm:geometry_energy`, appendix C) for a general
deterministic schedule `β : ℕ → ℝ` with `β_t ∈ (0, 1)`.

* `bidiagMat β T` (`B_T`), `tridiagMat β T = B_T B_Tᵀ` (`M_T^{-1}`)
* `bidiagMat_mul_lowerFactorMat`, `tridiagMat_mul_normKernelMat`
* `normKernelLin`, `normKernelLin_isSymmetric`, `normKernelLin_pos`
* `specLower β T hT` (`m_T`), `specUpper β T hT` (`M_T`)
* `geometry_spectral_bounds`, `geometry_spectral_optimal`
* `geometry_energy` (**`thm:geometry_energy`** in operator form) and `geometry_energy_matrix`
-/
import EMA.Auxiliary.EigenvalueComparison
import EMA.Geometry.MatrixForm

namespace EMA

open Finset Module Real
open scoped Matrix

noncomputable section

/-- Lower bidiagonal factor `B_T` with diagonal `1` and subdiagonal `-a_t = -varrho β t`. -/
def bidiagMat (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if (j : ℕ) + 1 = (i : ℕ) then -varrho β i
    else 0

/-- Tridiagonal inverse kernel `M_T^{-1} = B_T B_Tᵀ`. -/
def tridiagMat (β : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  bidiagMat β T * (bidiagMat β T)ᵀ

private lemma mat_mul_eq_one_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hsurj : Function.Surjective (Matrix.toLin' A) := fun y =>
    ⟨Matrix.toLin' B y, by
      change A *ᵥ (B *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩
  have hinj : Function.Injective (Matrix.toLin' A) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  ext i j
  have hvec : (B * A) *ᵥ Pi.single j (1 : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1 :=
    hinj (by
      change A *ᵥ ((B * A) *ᵥ Pi.single j 1) =
        A *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1)
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.one_mulVec])
  have hpt := congrFun hvec i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hpt

/-- Entrywise left inverse `B_T R_T = I_T`. -/
theorem bidiagMat_mul_lowerFactorMat {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T : ℕ) :
    bidiagMat β T * lowerFactorMat β T = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, bidiagMat, lowerFactorMat, Matrix.of_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact lowerFactor_diag hβ1 i
      · have hjpos : ¬ (j : ℕ) ≤ (i : ℕ) := by
          intro h; apply hij; exact Fin.ext (by omega)
        simp [lowerFactor, hij, hjpos]
    · intro k _ hki
      have hne : (k : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [Ne.symm hki, hne]
    · intro h; exact absurd (mem_univ i) h
  · let im : Fin T := ⟨(i : ℕ) - 1, by omega⟩
    have him_ne : im ≠ i := by intro h; have := congrArg Fin.val h; dsimp [im] at this; omega
    have him_succ : (im : ℕ) + 1 = (i : ℕ) := by dsimp [im]; omega
    have hsum : ∑ k : Fin T,
        (if i = k then (1 : ℝ) else if (k : ℕ) + 1 = (i : ℕ) then -varrho β i else 0)
          * lowerFactor β k j
        = lowerFactor β i j - varrho β i * lowerFactor β im j := by
      rw [Finset.sum_eq_add i im (Ne.symm him_ne)]
      · simp only [↓reduceIte, one_mul, Ne.symm him_ne, him_succ]; ring
      · intro k _ ⟨hki, hkim⟩
        have hne : (k : ℕ) + 1 ≠ (i : ℕ) := by
          intro heq; apply hkim; exact Fin.ext (by dsimp [im]; omega)
        simp [Ne.symm hki, hne]
      · intro h; exact absurd (mem_univ i) h
      · intro h; exact absurd (mem_univ im) h
    rw [hsum]
    have hact := lowerFactor_bidiagonal_action hβ0 hβ1 (im : ℕ) (j : ℕ)
    rw [him_succ] at hact
    rw [hact]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, hne]

theorem lowerFactorMat_mul_bidiagMat {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T : ℕ) :
    lowerFactorMat β T * bidiagMat β T = 1 :=
  mat_mul_eq_one_comm (bidiagMat_mul_lowerFactorMat hβ0 hβ1 T)

/-- `M_T^{-1} M_T = I_T`. -/
theorem tridiagMat_mul_normKernelMat {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T : ℕ) :
    tridiagMat β T * normKernelMat β T = 1 := by
  rw [tridiagMat, normKernelMat_gram hβ0 hβ1]
  have hT : (bidiagMat β T)ᵀ * (lowerFactorMat β T)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, lowerFactorMat_mul_bidiagMat hβ0 hβ1, Matrix.transpose_one]
  calc bidiagMat β T * (bidiagMat β T)ᵀ * ((lowerFactorMat β T)ᵀ * lowerFactorMat β T)
      = bidiagMat β T * ((bidiagMat β T)ᵀ * (lowerFactorMat β T)ᵀ) * lowerFactorMat β T := by
        simp only [Matrix.mul_assoc]
    _ = bidiagMat β T * lowerFactorMat β T := by rw [hT, Matrix.mul_one]
    _ = 1 := bidiagMat_mul_lowerFactorMat hβ0 hβ1 T

theorem normKernelMat_mul_tridiagMat {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T : ℕ) :
    normKernelMat β T * tridiagMat β T = 1 :=
  mat_mul_eq_one_comm (tridiagMat_mul_normKernelMat hβ0 hβ1 T)

/-- The symmetric linear operator on `ℝ^T` associated with `M_T = normKernelMat β T`. -/
def normKernelLin (β : ℕ → ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin T) →ₗ[ℝ] EuclideanSpace ℝ (Fin T) :=
  Matrix.toEuclideanLin (normKernelMat β T)

lemma normKernelMat_isSymm (β : ℕ → ℝ) (T : ℕ) : (normKernelMat β T).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, normKernelMat]
  exact normKernel_comm β T j i

lemma normKernelLin_isSymmetric (β : ℕ → ℝ) (T : ℕ) : (normKernelLin β T).IsSymmetric := by
  rw [normKernelLin, Matrix.isSymmetric_toEuclideanLin_iff]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact normKernelMat_isSymm β T

lemma inner_normKernelLin (β : ℕ → ℝ) (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    inner ℝ y (normKernelLin β T y) = (⇑y) ⬝ᵥ (normKernelMat β T *ᵥ (⇑y)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

lemma normKernelLin_pos {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (T : ℕ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : y ≠ 0) :
    0 < inner ℝ y (normKernelLin β T y) := by
  rw [inner_normKernelLin, normKernelMat_gram hβ0 hβ1, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  set z : Fin T → ℝ := lowerFactorMat β T *ᵥ (⇑y) with hz
  have hz_ne : z ≠ 0 := by
    intro h0
    have hy0 : (⇑y : Fin T → ℝ) = 0 := by
      calc (⇑y : Fin T → ℝ) = (1 : Matrix (Fin T) (Fin T) ℝ) *ᵥ (⇑y) := by simp
        _ = (bidiagMat β T * lowerFactorMat β T) *ᵥ (⇑y) := by
            rw [bidiagMat_mul_lowerFactorMat hβ0 hβ1]
        _ = bidiagMat β T *ᵥ z := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    apply hy
    ext i; exact congrFun hy0 i
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz_ne
  have hsum : 0 < ∑ j : Fin T, z j * z j :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg (z j)) ⟨i, mem_univ i, mul_self_pos.mpr hi⟩
  simpa [dotProduct] using hsum

/-- Largest eigenvalue `M_T` of `M_T = D_T^{-1/2} K_T D_T^{-1/2}` (`T ≥ 1`). -/
def specUpper (β : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T) : ℝ :=
  (normKernelLin_isSymmetric β T).eigenvalues finrank_euclideanSpace_fin ⟨0, by omega⟩

/-- Smallest eigenvalue `m_T` of `M_T = D_T^{-1/2} K_T D_T^{-1/2}` (`T ≥ 1`). -/
def specLower (β : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T) : ℝ :=
  (normKernelLin_isSymmetric β T).eigenvalues finrank_euclideanSpace_fin ⟨T - 1, by omega⟩

lemma normKernelLin_eigenvalue_pos {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T : ℕ) (i : Fin T) :
    0 < (normKernelLin_isSymmetric β T).eigenvalues finrank_euclideanSpace_fin i := by
  set hS := normKernelLin_isSymmetric β T
  set e := hS.eigenvectorBasis finrank_euclideanSpace_fin i
  have he1 : ‖e‖ = 1 := (hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1; norm_num at he1
  have hpos := normKernelLin_pos hβ0 hβ1 T he0
  have heq : inner ℝ e (normKernelLin β T e)
      = hS.eigenvalues finrank_euclideanSpace_fin i := by
    rw [hS.apply_eigenvectorBasis finrank_euclideanSpace_fin i, inner_smul_right,
      real_inner_self_eq_norm_sq, he1, one_pow, mul_one]
    simp
  rwa [heq] at hpos

theorem specLower_pos {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {T : ℕ}
    (hT : 1 ≤ T) : 0 < specLower β T hT :=
  normKernelLin_eigenvalue_pos hβ0 hβ1 T ⟨T - 1, by omega⟩

theorem specLower_le_specUpper (β : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    specLower β T hT ≤ specUpper β T hT :=
  (normKernelLin_isSymmetric β T).eigenvalues_antitone finrank_euclideanSpace_fin
    (Fin.mk_le_mk.mpr (by omega))

theorem specUpper_pos {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {T : ℕ}
    (hT : 1 ≤ T) : 0 < specUpper β T hT :=
  lt_of_lt_of_le (specLower_pos hβ0 hβ1 hT) (specLower_le_specUpper β hT)

/-- Two-sided Rayleigh quotient bound for `M_T`. -/
theorem normKernelLin_rayleigh (β : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T)
    (y : EuclideanSpace ℝ (Fin T)) :
    specLower β T hT * ‖y‖ ^ 2 ≤ inner ℝ y (normKernelLin β T y) ∧
    inner ℝ y (normKernelLin β T y) ≤ specUpper β T hT * ‖y‖ ^ 2 := by
  set hS := normKernelLin_isSymmetric β T
  set b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  rw [inner_apply_eq_sum_eigenvalues hS finrank_euclideanSpace_fin y,
    ← b.sum_sq_inner_right y, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hS.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.mk_le_mk.mpr (by omega))
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hS.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.mk_le_mk.mpr (Nat.zero_le _))

section OperatorSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reduction of `vᵀ Σ_T v` and `vᵀ E_T v` to the normalized kernel `M_T`. -/
lemma histCov_eq_normKernelLin {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (v : E) :
    let y : EuclideanSpace ℝ (Fin T) :=
      WithLp.toLp 2 fun t : Fin T =>
        Real.sqrt ((1 - β t) * retProd β t T) * (α t * inner ℝ v (u t))
    inner ℝ v (updateEnergy β α u T v) = ‖y‖ ^ 2 ∧
    inner ℝ v (histCov β (online w₀ α u) T v) = inner ℝ y (normKernelLin β T y) := by
  intro y
  have hd_pos : ∀ t : Fin T, 0 < (1 - β t) * retProd β t T := fun t =>
    mul_pos (sub_pos.mpr (hβ1 t)) (retProd_pos hβ0 t T)
  constructor
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [updateEnergy, sum_apply, _root_.smul_apply, inner_sum, inner_smul_right,
      inner_outer_self]
    rw [← Fin.sum_univ_eq_sum_range (fun t =>
      α t ^ 2 * (1 - β t) * retProd β t T * inner ℝ v (u t) ^ 2) T]
    refine sum_congr rfl fun t _ => ?_
    have hy : y t = Real.sqrt ((1 - β t) * retProd β t T) * (α t * inner ℝ v (u t)) := rfl
    rw [hy, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd_pos t).le]
    ring
  · rw [inner_histCov_kernel (fun t => (hβ0 t).ne'), inner_normKernelLin]
    simp only [dotProduct, Matrix.mulVec, normKernelMat, mul_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      ∑ j ∈ range T, histKernel β T i j * ((α i * inner ℝ v (u i)) * (α j * inner ℝ v (u j)))) T]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      histKernel β T i j * ((α i * inner ℝ v (u i)) * (α j * inner ℝ v (u j)))) T]
    refine sum_congr rfl fun j _ => ?_
    have hyi : (⇑y : Fin T → ℝ) i = Real.sqrt ((1 - β i) * retProd β i T) * (α i * inner ℝ v (u i)) := rfl
    have hyj : (⇑y : Fin T → ℝ) j = Real.sqrt ((1 - β j) * retProd β j T) * (α j * inner ℝ v (u j)) := rfl
    rw [hyi, hyj, normKernel, Real.sqrt_mul (hd_pos i).le]
    have hsi : Real.sqrt ((1 - β i) * retProd β i T) ≠ 0 := (Real.sqrt_pos.2 (hd_pos i)).ne'
    have hsj : Real.sqrt ((1 - β j) * retProd β j T) ≠ 0 := (Real.sqrt_pos.2 (hd_pos j)).ne'
    field_simp [hsi, hsj]

/-- `eq:geometry_spectral`: `m_T E_T ⪯ Σ_T ⪯ M_T E_T`. -/
theorem geometry_spectral_bounds {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    specLower β T hT • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
    histCov β (online w₀ α u) T ≤ specUpper β T hT • updateEnergy β α u T := by
  rw [loewner_le_iff (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) (isSymm_histCov _ _ _),
    loewner_le_iff (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))]
  constructor <;> intro v
  · obtain ⟨hE, hS⟩ := histCov_eq_normKernelLin hβ0 hβ1 w₀ α u T v
    simp only [_root_.smul_apply, inner_smul_right, hE, hS]
    exact (normKernelLin_rayleigh β hT _).1
  · obtain ⟨hE, hS⟩ := histCov_eq_normKernelLin hβ0 hβ1 w₀ α u T v
    simp only [_root_.smul_apply, inner_smul_right, hE, hS]
    exact (normKernelLin_rayleigh β hT _).2

private lemma build_eigenvector_updates {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T : ℕ) (w₀ : E) {α G : ℝ} (hα : 0 < α) (hG : 0 < G) (e : E) (he : ‖e‖ = 1)
    (ev : EuclideanSpace ℝ (Fin T)) (hev1 : ‖ev‖ = 1) (μ : ℝ)
    (hev : normKernelLin β T ev = μ • ev) :
    ∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
      0 < inner ℝ e (updateEnergy β (fun _ => α) u T e) ∧
      inner ℝ e (histCov β (online w₀ (fun _ => α) u) T e)
        = μ * inner ℝ e (updateEnergy β (fun _ => α) u T e) := by
  let c : Fin T → ℝ := fun t => α * Real.sqrt ((1 - β t) * retProd β t T)
  have hcpos : ∀ t : Fin T, 0 < c t := fun t =>
    mul_pos hα (Real.sqrt_pos.2 (mul_pos (sub_pos.mpr (hβ1 t)) (retProd_pos hβ0 t T)))
  let f : Fin T → ℝ := fun s => |ev.ofLp s| / c s
  have hf_nn : ∀ s : Fin T, 0 ≤ f s := fun s => div_nonneg (abs_nonneg _) (hcpos s).le
  have hsum_nn : 0 ≤ ∑ s : Fin T, f s := sum_nonneg fun s _ => hf_nn s
  let S : ℝ := 1 + ∑ s : Fin T, f s
  have hSpos : 0 < S := by dsimp [S]; linarith
  let u : ℕ → E := fun t =>
    if h : t < T then ((G / S) * (ev.ofLp ⟨t, h⟩ / c ⟨t, h⟩)) • e else 0
  have hy : (WithLp.toLp 2 fun t : Fin T =>
      Real.sqrt ((1 - β t) * retProd β t T) * (α * inner ℝ e (u t))) = (G / S) • ev := by
    ext t
    change Real.sqrt ((1 - β t) * retProd β t T) * (α * inner ℝ e (u (t : ℕ)))
      = (G / S) * ev.ofLp t
    have hlt : (t : ℕ) < T := t.isLt
    have hut : u (t : ℕ) = ((G / S) * (ev.ofLp t / c t)) • e := by
      simp [u, hlt]
    rw [hut, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hs : Real.sqrt ((1 - β t) * retProd β t T) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (sub_pos.mpr (hβ1 t)) (retProd_pos hβ0 t T))).ne'
    dsimp [c]
    field_simp [hα.ne', hs]
  obtain ⟨hE, hCov⟩ := histCov_eq_normKernelLin hβ0 hβ1 w₀ (fun _ => α) u T e
  refine ⟨u, ?_, ?_, ?_⟩
  · intro t
    by_cases h : t < T
    · have hut : u t = ((G / S) * (ev.ofLp ⟨t, h⟩ / c ⟨t, h⟩)) • e := by
        simp [u, h]
      rw [hut, norm_smul, he, mul_one]
      simp only [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos hG, abs_of_pos hSpos, abs_of_pos (hcpos ⟨t, h⟩)]
      have hmem : f ⟨t, h⟩ ≤ ∑ s : Fin T, f s :=
        Finset.single_le_sum (f := f) (fun s _ => hf_nn s) (mem_univ (⟨t, h⟩ : Fin T))
      have hle : |ev.ofLp ⟨t, h⟩| / c ⟨t, h⟩ ≤ S := by
        change f ⟨t, h⟩ ≤ 1 + ∑ s : Fin T, f s
        linarith
      calc G / S * (|ev.ofLp ⟨t, h⟩| / c ⟨t, h⟩) ≤ G / S * S :=
            mul_le_mul_of_nonneg_left hle (div_nonneg hG.le hSpos.le)
        _ = G := div_mul_cancel₀ G hSpos.ne'
    · have hut : u t = 0 := by simp [u, h]
      rw [hut, norm_zero]
      exact hG.le
  · rw [hE, hy, norm_smul, hev1, mul_one, Real.norm_eq_abs, abs_of_pos (div_pos hG hSpos)]
    positivity
  · rw [hE, hCov, hy, map_smul, hev, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, hev1, mul_one, Real.norm_eq_abs,
      abs_of_pos (div_pos hG hSpos)]
    simp only [conj_trivial]
    ring

/-- Optimality of `m_T` and `M_T`, even for constant learning rates `α > 0` and bounded
updates `‖u_t‖ ≤ G`. -/
theorem geometry_spectral_optimal [Nontrivial E] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) {T : ℕ} (hT : 1 ≤ T) (w₀ : E) {α G : ℝ} (hα : 0 < α) (hG : 0 < G) :
    (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
      ∀ C : ℝ, histCov β (online w₀ (fun _ => α) u) T
        ≤ C • updateEnergy β (fun _ => α) u T → specUpper β T hT ≤ C) ∧
    (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
      ∀ C : ℝ, C • updateEnergy β (fun _ => α) u T
        ≤ histCov β (online w₀ (fun _ => α) u) T → C ≤ specLower β T hT) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hS := normKernelLin_isSymmetric β T
  constructor
  · let k : Fin T := ⟨0, by omega⟩
    obtain ⟨u, hu, hEpos, heq⟩ := build_eigenvector_updates hβ0 hβ1 T w₀ hα hG e he
      (hS.eigenvectorBasis finrank_euclideanSpace_fin k)
      ((hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 k)
      (specUpper β T hT)
      (by simp [specUpper, k])
    refine ⟨u, hu, fun C hC => ?_⟩
    rw [loewner_le_iff (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))] at hC
    have hCe := hC e
    simp only [_root_.smul_apply, inner_smul_right] at hCe
    rw [heq] at hCe
    exact le_of_mul_le_mul_right hCe hEpos
  · let k : Fin T := ⟨T - 1, by omega⟩
    obtain ⟨u, hu, hEpos, heq⟩ := build_eigenvector_updates hβ0 hβ1 T w₀ hα hG e he
      (hS.eigenvectorBasis finrank_euclideanSpace_fin k)
      ((hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 k)
      (specLower β T hT)
      (by simp [specLower, k])
    refine ⟨u, hu, fun C hC => ?_⟩
    rw [loewner_le_iff (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) (isSymm_histCov _ _ _)] at hC
    have hCe := hC e
    simp only [_root_.smul_apply, inner_smul_right] at hCe
    rw [heq] at hCe
    exact le_of_mul_le_mul_right hCe hEpos

/-- **`thm:geometry_energy`** (appendix C, general schedule `β_t ∈ (0, 1)`):
positivity, two-sided Loewner sandwich `m_T E_T ⪯ Σ_T ⪯ M_T E_T`, and optimality of both
constants even for constant learning rates and bounded updates. -/
theorem geometry_energy [Nontrivial E] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    0 < specLower β T hT ∧
    specLower β T hT ≤ specUpper β T hT ∧
    (∀ (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E),
      specLower β T hT • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
      histCov β (online w₀ α u) T ≤ specUpper β T hT • updateEnergy β α u T) ∧
    (∀ (w₀ : E) (α G : ℝ), 0 < α → 0 < G →
      (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
        ∀ C : ℝ, histCov β (online w₀ (fun _ => α) u) T
          ≤ C • updateEnergy β (fun _ => α) u T → specUpper β T hT ≤ C) ∧
      (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
        ∀ C : ℝ, C • updateEnergy β (fun _ => α) u T
          ≤ histCov β (online w₀ (fun _ => α) u) T → C ≤ specLower β T hT)) :=
  ⟨specLower_pos hβ0 hβ1 hT, specLower_le_specUpper β hT,
    fun w₀ α u => geometry_spectral_bounds hβ0 hβ1 w₀ α u hT,
    fun w₀ _ _ hα hG => geometry_spectral_optimal hβ0 hβ1 hT w₀ hα hG⟩

end OperatorSpace

/-- **`thm:geometry_energy`, matrix form** on `ℝ^d` (`d ≥ 1`, general schedule `β_t ∈ (0, 1)`). -/
theorem geometry_energy_matrix {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) {T : ℕ} (hT : 1 ≤ T) :
    0 < specLower β T hT ∧
    specLower β T hT ≤ specUpper β T hT ∧
    (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)),
      (histCovMat β (online w₀ α u) T - specLower β T hT • updateEnergyMat β α u T).PosSemidef ∧
      (specUpper β T hT • updateEnergyMat β α u T - histCovMat β (online w₀ α u) T).PosSemidef) ∧
    (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α G : ℝ), 0 < α → 0 < G →
      (∃ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
        (C • updateEnergyMat β (fun _ => α) u T
            - histCovMat β (online w₀ (fun _ => α) u) T).PosSemidef →
          specUpper β T hT ≤ C) ∧
      (∃ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
        (histCovMat β (online w₀ (fun _ => α) u) T
            - C • updateEnergyMat β (fun _ => α) u T).PosSemidef →
          C ≤ specLower β T hT)) := by
  have : NeZero d := ⟨by omega⟩
  have h := geometry_energy (E := EuclideanSpace ℝ (Fin d)) hβ0 hβ1 hT
  simp only [smul_energy_le_iff, le_smul_energy_iff] at h
  exact h

end

end EMA
