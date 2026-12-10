/-
Idealized exact polar factor and the Muon row of `prop:optimizer_updates` (appendix A).

Paper: for `X ∈ ℝ^{p×q}` with compact SVD `X = P D Rᵀ` retaining the positive singular values,
`pol(X) = P Rᵀ`, `pol(0) = 0`. Since `R` spans the eigenvectors of `XᵀX` with positive
eigenvalues `σ_i²` and `P = X R D⁻¹`, this is `pol(X) = X (XᵀX)^{+1/2}` where `(·)^{+1/2}` is the
Moore–Penrose inverse square root `U diag(f(λ)) Uᵀ`, `f(λ) = λ^{-1/2}` for `λ > 0` and `0` otherwise,
for any orthonormal eigendecomposition `XᵀX = U diag(λ) Uᵀ`. We define `pol` by this formula
with Mathlib's eigendecomposition (`Matrix.IsHermitian.eigenvectorUnitary`), and prove in
`pol_of_svd` that `pol(P D Rᵀ) = P Rᵀ` for every compact SVD (`PᵀP = RᵀR = I_r`, `D = diag(σ)`,
`σ > 0`). So `pol` is the paper's polar factor, independently of the chosen SVD, and
`pol 0 = 0`.

Over `ℝ`, `Xᴴ = Xᵀ` and `star U = Uᵀ`.

* `pol_of_svd`        : agreement with the compact-SVD definition `P Rᵀ`.
* `sum_sq_pol`        : `‖pol X‖_F² = rank X` (`eq:muon_update_bounds`), including `X = 0`.
* `pol_neg`           : `pol(-X) = -pol(X)`.
* `muon_norm_le`      : `‖vec(pol(mat(m_t)))‖ ≤ √(min p q)`.
* `muon_not_lipschitz`: no finite uniform sensitivity constant ("κ_t = +∞").
-/
import EMA.Foundations.OptimizerBounds

namespace EMA

open Finset Matrix

noncomputable section

variable {p q : ℕ}

/-- `f(λ) = λ^{-1/2}` for `λ > 0`, `0` otherwise. -/
def invSqrtPos (x : ℝ) : ℝ := if 0 < x then (√x)⁻¹ else 0

/-- Moore–Penrose inverse square root of a symmetric matrix, through Mathlib's spectral
decomposition (`0` for non-symmetric input, which never occurs below). -/
def psdInvSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      * diagonal (fun i => invSqrtPos (hA.eigenvalues i))
      * star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  else 0

/-- Exact polar factor `pol(X) = X (XᵀX)^{+1/2}`. -/
def pol (X : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ := X * psdInvSqrt (Xᴴ * X)

lemma pol_neg (X : Matrix (Fin p) (Fin q) ℝ) : pol (-X) = -pol X := by
  simp [pol]

lemma pol_zero : pol (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by simp [pol]

lemma psdInvSqrt_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    psdInvSqrt A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      * diagonal (fun i => invSqrtPos (hA.eigenvalues i))
      * star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  unfold psdInvSqrt
  simp only [hA, ↓reduceDIte]

/-- `∑_{ij} B_ij² = tr(BᵀB)` over `ℝ`. -/
lemma sum_sq_eq_trace (B : Matrix (Fin p) (Fin q) ℝ) :
    ∑ i, ∑ j, B i j ^ 2 = (Bᴴ * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, star_trivial]; ring

/-- `‖pol X‖_F² = #{i : λ_i(XᵀX) > 0}`. -/
lemma sum_sq_pol_eq_card (X : Matrix (Fin p) (Fin q) ℝ) :
    ∑ i, ∑ j, pol X i j ^ 2
      = ((univ.filter fun k => 0 < (isHermitian_conjTranspose_mul_self X).eigenvalues k).card
          : ℝ) := by
  set hA := isHermitian_conjTranspose_mul_self X
  set U : Matrix (Fin q) (Fin q) ℝ := (hA.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ)
  set lam := hA.eigenvalues
  set Dp : Matrix (Fin q) (Fin q) ℝ := diagonal (fun i => invSqrtPos (lam i))
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hΛ : star U * (Xᴴ * X) * U = diagonal lam := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    have e : (RCLike.ofReal ∘ hA.eigenvalues : Fin q → ℝ) = lam := by
      funext i; rfl
    rw [Unitary.conjStarAlgAut_star_apply, e] at this
    exact this
  have hDp : Dpᴴ = Dp := by
    show (diagonal _)ᴴ = diagonal _
    rw [diagonal_conjTranspose, star_trivial]
  have hpol : pol X = X * (U * Dp * star U) := by
    rw [pol, psdInvSqrt_eq _ hA]
  have hprod : (pol X)ᴴ * pol X = U * (Dp * diagonal lam * Dp) * star U := by
    rw [hpol, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hDp, ← hΛ]
    simp only [star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hdiag : Dp * diagonal lam * Dp
      = diagonal (fun i => if 0 < lam i then (1 : ℝ) else 0) := by
    simp only [Dp, diagonal_mul_diagonal]
    congr 1; funext i
    simp only [invSqrtPos]
    split_ifs with h
    · have hs : 0 < √(lam i) := Real.sqrt_pos.mpr h
      have h2 := Real.mul_self_sqrt h.le
      field_simp
      nlinarith
    · simp
  rw [sum_sq_eq_trace, hprod, hdiag, trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
  simp [Finset.sum_boole]

/-- `eq:muon_update_bounds`: `‖pol X‖_F² = rank X` (also at `X = 0`). -/
theorem sum_sq_pol (X : Matrix (Fin p) (Fin q) ℝ) :
    ∑ i, ∑ j, pol X i j ^ 2 = (X.rank : ℝ) := by
  set hA := isHermitian_conjTranspose_mul_self X
  have hpsd := posSemidef_conjTranspose_mul_self X
  rw [sum_sq_pol_eq_card, ← rank_conjTranspose_mul_self X, hA.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  congr 2
  refine filter_congr fun k _ => ?_
  have := hpsd.eigenvalues_nonneg k
  constructor
  · intro h; exact h.ne'
  · intro h; exact lt_of_le_of_ne this (Ne.symm h)

/-! ### Agreement with the compact-SVD definition -/

/-- The inverse square root acts on Mathlib's eigenvectors by `f(λ_j)`. -/
lemma psdInvSqrt_mulVec_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (j : Fin n) :
    psdInvSqrt A *ᵥ ⇑(hA.eigenvectorBasis j)
      = invSqrtPos (hA.eigenvalues j) • ⇑(hA.eigenvectorBasis j) := by
  rw [psdInvSqrt_eq A hA, ← mulVec_mulVec, hA.star_eigenvectorUnitary_mulVec, ← mulVec_mulVec,
    diagonal_mulVec_single, mul_one, ← hA.eigenvectorUnitary_mulVec, ← mulVec_smul]
  congr 1
  ext i
  simp [Pi.single_apply]

/-- Two matrices agreeing on Mathlib's orthonormal eigenbasis are equal. -/
lemma eq_of_mulVec_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ j, M *ᵥ ⇑(hA.eigenvectorBasis j) = N *ᵥ ⇑(hA.eigenvectorBasis j)) : M = N := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hMU : M * U = N * U := by
    ext i j
    have := congrFun (h j) i
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simpa [mulVec, dotProduct, U] using this
  have hUs : U * star U = 1 := Unitary.coe_mul_star_self _
  calc M = M * U * star U := by rw [Matrix.mul_assoc, hUs, Matrix.mul_one]
    _ = N * U * star U := by rw [hMU]
    _ = N := by rw [Matrix.mul_assoc, hUs, Matrix.mul_one]

/-- Fidelity of `pol` to the paper's definition: if `X = P D Rᵀ` is a compact singular value
decomposition (`PᵀP = I_r`, `RᵀR = I_r`, `D = diag(σ)` with all `σ_i > 0`), then
`pol(X) = P Rᵀ`. -/
theorem pol_of_svd {r : ℕ} (P : Matrix (Fin p) (Fin r) ℝ) (R : Matrix (Fin q) (Fin r) ℝ)
    (σ : Fin r → ℝ) (hP : Pᵀ * P = 1) (hR : Rᵀ * R = 1) (hσ : ∀ i, 0 < σ i) :
    pol (P * diagonal σ * Rᵀ) = P * Rᵀ := by
  set X := P * diagonal σ * Rᵀ
  set A := Xᴴ * X
  have hA : A.IsHermitian := isHermitian_conjTranspose_mul_self X
  have hXt : Xᴴ = R * diagonal σ * Pᵀ := by
    simp only [X, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have hAeq : A = R * (diagonal (fun i => σ i ^ 2) * Rᵀ) := by
    rw [show A = Xᴴ * X from rfl, hXt]
    simp only [X, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
      diagonal_mul_diagonal]
    simp only [sq]
  set N := R * diagonal (fun i => (σ i)⁻¹) * Rᵀ
  -- action of `N` on eigenvectors of `A`
  have hN : ∀ (v : Fin q → ℝ) (μ : ℝ), A *ᵥ v = μ • v → N *ᵥ v = invSqrtPos μ • v := by
    intro v μ hv
    set w := Rᵀ *ᵥ v
    have hw : ∀ i, σ i ^ 2 * w i = μ * w i := by
      have h1 : Rᵀ *ᵥ (A *ᵥ v) = diagonal (fun i => σ i ^ 2) *ᵥ w := by
        rw [hAeq, mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mul, ← mulVec_mulVec]
      rw [hv, mulVec_smul] at h1
      intro i
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at this
      linarith
    have hRw : A *ᵥ v = R *ᵥ (μ • w) := by
      rw [hAeq, ← mulVec_mulVec, ← mulVec_mulVec]
      congr 1
      ext i; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; exact hw i
    rw [show N *ᵥ v = R *ᵥ (diagonal (fun i => (σ i)⁻¹) *ᵥ w) by
      simp only [N, w, mulVec_mulVec, Matrix.mul_assoc]]
    unfold invSqrtPos
    split_ifs with hμ
    · have hvR : v = R *ᵥ w := by
        have := hv.symm.trans hRw
        rw [mulVec_smul] at this
        exact smul_right_injective _ hμ.ne' this
      have hdw : diagonal (fun i => (σ i)⁻¹) *ᵥ w = (√μ)⁻¹ • w := by
        ext i
        simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hwi : w i = 0
        · rw [hwi]; ring
        · have h2 : σ i ^ 2 = μ := mul_right_cancel₀ hwi (hw i)
          have : σ i = √μ := by rw [← h2, Real.sqrt_sq (hσ i).le]
          rw [this]
      rw [hdw, mulVec_smul, ← hvR]
    · have hw0 : w = 0 := by
        ext i
        have h1 := hw i
        have h2 : 0 < σ i ^ 2 - μ := by
          have := pow_pos (hσ i) 2; have := not_lt.mp hμ; linarith
        have : (σ i ^ 2 - μ) * w i = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · simpa using h
      rw [hw0, mulVec_zero, mulVec_zero, zero_smul]
  have hinv : psdInvSqrt A = N := by
    refine eq_of_mulVec_eigen hA fun j => ?_
    rw [psdInvSqrt_mulVec_eigen hA j, hN _ _ (hA.mulVec_eigenvectorBasis j)]
  show X * psdInvSqrt A = P * Rᵀ
  rw [hinv]
  simp only [X, N, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
    diagonal_mul_diagonal]
  have : (fun i => σ i * (σ i)⁻¹) = fun _ => (1 : ℝ) := by
    funext i; exact mul_inv_cancel₀ (hσ i).ne'
  rw [this, diagonal_one, Matrix.one_mul]

/-- Vectorization `vec : ℝ^{p×q} → ℝ^{pq}` (coordinates indexed by `Fin p × Fin q`). -/
def vecM (X : Matrix (Fin p) (Fin q) ℝ) : Fin p × Fin q → ℝ := fun ij => X ij.1 ij.2

/-- Reshaping `mat : ℝ^{pq} → ℝ^{p×q}`. -/
def matV (x : Fin p × Fin q → ℝ) : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun i j => x (i, j)

lemma l2norm_vecM_sq (X : Matrix (Fin p) (Fin q) ℝ) :
    l2norm (vecM X) ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  rw [l2norm_sq, Fintype.sum_prod_type]; rfl

/-- Frobenius norm of the polar factor: `‖vec(pol X)‖ = √(rank X)`. -/
theorem l2norm_vecM_pol (X : Matrix (Fin p) (Fin q) ℝ) :
    l2norm (vecM (pol X)) = √(X.rank : ℝ) := by
  rw [← sum_sq_pol, ← l2norm_vecM_sq, Real.sqrt_sq (l2norm_nonneg _)]

/-- Idealized Muon direction `u_t = vec(pol(mat(m_t)))`. -/
def muonUpdate (β₁ : ℝ) (g : ℕ → Fin p × Fin q → ℝ) (t : ℕ) : Fin p × Fin q → ℝ :=
  vecM (pol (matV (momentum β₁ g t)))

/-- Muon magnitude bound `‖u_t‖ ≤ √(min{p,q})` (no assumption on the gradients). -/
theorem muon_norm_le (β₁ : ℝ) (g : ℕ → Fin p × Fin q → ℝ) (t : ℕ) :
    l2norm (muonUpdate β₁ g t) ≤ √(min p q : ℝ) := by
  rw [muonUpdate, l2norm_vecM_pol]
  refine Real.sqrt_le_sqrt ?_
  have h1 := rank_le_height (matV (momentum β₁ g t))
  have h2 := rank_le_width (matV (momentum β₁ g t))
  exact_mod_cast le_min h1 h2

/-- A nonzero matrix has positive rank. -/
lemma rank_pos_of_ne_zero {X : Matrix (Fin p) (Fin q) ℝ} (hX : X ≠ 0) : 0 < X.rank := by
  set hA := isHermitian_conjTranspose_mul_self X
  rw [← rank_conjTranspose_mul_self X, hA.rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  have hz : ∀ k, hA.eigenvalues k = 0 := fun k => by
    by_contra hk; exact h.false ⟨k, hk⟩
  have htr := hA.trace_eq_sum_eigenvalues
  simp only [hz, RCLike.ofReal_zero, sum_const_zero] at htr
  exact hX (trace_conjTranspose_mul_self_eq_zero_iff.mp htr)

/-- Muon has no finite uniform sensitivity constant ("κ_t = +∞"): for `p, q ≥ 1`, `β₁ < 1`,
`G > 0`, every time `t` and every real `κ`, there are two gradient histories with the same
(zero) preceding state, all gradients of norm `≤ G`, such that
`‖u_t - u'_t‖ > κ ‖g_t - g'_t‖` (inputs `h E₁₁` and `-h E₁₁`). -/
theorem muon_not_lipschitz (hp : 0 < p) (hq : 0 < q) {β₁ G : ℝ} (hβ1 : β₁ < 1) (hG : 0 < G)
    (t : ℕ) (κ : ℝ) :
    ∃ g g' : ℕ → Fin p × Fin q → ℝ, (∀ s < t, g s = g' s) ∧ (∀ s, l2norm (g s) ≤ G) ∧
      (∀ s, l2norm (g' s) ≤ G) ∧
      κ * l2norm (g t - g' t) < l2norm (muonUpdate β₁ g t - muonUpdate β₁ g' t) := by
  classical
  set i₀ : Fin p × Fin q := (⟨0, hp⟩, ⟨0, hq⟩)
  set h := min G (1 / (|κ| + 1))
  have hk : 0 < |κ| + 1 := by positivity
  have hh : 0 < h := lt_min hG (by positivity)
  have hhG : h ≤ G := min_le_left _ _
  have hhk : h ≤ 1 / (|κ| + 1) := min_le_right _ _
  set e : Fin p × Fin q → ℝ := fun i => if i = i₀ then h else 0
  let g : ℕ → Fin p × Fin q → ℝ := fun s => if s = t then e else 0
  let g' : ℕ → Fin p × Fin q → ℝ := fun s => if s = t then -e else 0
  have he : l2norm e = h := by rw [l2norm_single, abs_of_pos hh]
  have hneg : l2norm (-e) = h := by
    have : -e = fun i => if i = i₀ then -h else 0 := by
      funext i; simp only [e, Pi.neg_apply]; split_ifs <;> simp
    rw [this, l2norm_single, abs_neg, abs_of_pos hh]
  have hzero : l2norm (0 : Fin p × Fin q → ℝ) = 0 := by simp [l2norm]
  -- momentum with zero preceding state
  have hm : ∀ (c : ℝ), momentum β₁ (fun s => if s = t then c • e else 0) t = ((1 - β₁) * c) • e := by
    intro c
    rw [momentum_eq, sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [sum_eq_zero fun s hs => by
      simp [show s ≠ t from (mem_range.mp hs).ne]]
    simp [smul_smul]
  have hg : g = fun s => if s = t then (1 : ℝ) • e else 0 := by simp [g]
  have hg' : g' = fun s => if s = t then (-1 : ℝ) • e else 0 := by simp [g']
  set X := matV ((1 - β₁) • e)
  have hX' : matV (((1 - β₁) * -1) • e) = -X := by
    ext i j; simp only [X, matV, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.neg_apply]
    ring
  have hXne : X ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ⟨0, hp⟩) ⟨0, hq⟩
    simp [X, matV, e, i₀] at this
    rcases this with h1 | h1
    · linarith
    · linarith
  have hrank : (1 : ℝ) ≤ X.rank := by exact_mod_cast rank_pos_of_ne_zero hXne
  refine ⟨g, g', fun s hs => by simp [g, g', hs.ne], fun s => ?_, fun s => ?_, ?_⟩
  · simp only [g]; split_ifs
    · rw [he]; exact hhG
    · rw [hzero]; exact hG.le
  · simp only [g']; split_ifs
    · rw [hneg]; exact hhG
    · rw [hzero]; exact hG.le
  · have hdiff : muonUpdate β₁ g t - muonUpdate β₁ g' t = (2 : ℝ) • vecM (pol X) := by
      simp only [muonUpdate]
      rw [hg, hg', hm, hm, mul_one, hX', pol_neg]
      funext i; simp only [vecM, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.neg_apply]
      ring
    have hgt : g t - g' t = (2 : ℝ) • e := by simp [g, g', two_smul]
    rw [hdiff, hgt]
    have hs : ∀ x : Fin p × Fin q → ℝ, l2norm ((2 : ℝ) • x) = 2 * l2norm x := by
      intro x; simp [l2norm, norm_smul]
    rw [hs, hs, he, l2norm_vecM_pol]
    have h1 : 1 ≤ √(X.rank : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hrank
    have : κ * h < 1 := by
      calc κ * h ≤ |κ| * h := mul_le_mul_of_nonneg_right (le_abs_self κ) hh.le
        _ ≤ |κ| * (1 / (|κ| + 1)) := mul_le_mul_of_nonneg_left hhk (abs_nonneg κ)
        _ < 1 := by rw [mul_one_div, div_lt_one hk]; linarith
    nlinarith

end

end EMA
