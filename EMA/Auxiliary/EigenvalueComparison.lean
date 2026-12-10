/-
Eigenvalue comparison for symmetric operators (the Courant–Fischer step in the proof of
`thm:geometry_energy`). Mathlib (pinned `v4.36.0`) has ordered eigenvalues
`LinearMap.IsSymmetric.eigenvalues` (sorted decreasingly, `eigenvalues_antitone`) but no
Courant–Fischer/Weyl monotonicity, so we prove the comparison we need directly.

* `inner_apply_eq_sum_eigenvalues` : `vᵀ A v = ∑ᵢ λᵢ(A) ⟪eᵢ, v⟫²` for an eigenbasis `eᵢ`.
* `eigenvalues_le_of_inner_le` : if `vᵀ A v ≤ c · vᵀ B v` for all `v` (`c ≥ 0`), then
  `λ_k(A) ≤ c λ_k(B)` for every `k` (decreasing order, `k : Fin n`, `n = dim E`).
* `eigenvalues_mono` : Loewner monotonicity `A ⪯ B ⇒ λ_k(A) ≤ λ_k(B)` (`c = 1`).

Proof (dimension count, as in Courant–Fischer): with eigenbases `aᵢ` of `A` and `bᵢ` of `B`,
the linear map `v ↦ (⟪aᵢ,v⟫)_{i>k} ⊕ (⟪bᵢ,v⟫)_{i<k}` goes into a space of dimension `n-1 < n`,
so it has a nonzero kernel vector `v`. Then `λ_k(A)‖v‖² ≤ vᵀAv ≤ c vᵀBv ≤ c λ_k(B)‖v‖²`.
-/
import Mathlib

namespace EMA

open Finset Module

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quadratic form in an orthonormal eigenbasis: `vᵀ A v = ∑ᵢ λᵢ ⟪eᵢ, v⟫²`. -/
theorem inner_apply_eq_sum_eigenvalues {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {n : ℕ}
    (hn : finrank ℝ E = n) (v : E) :
    inner ℝ v (A v)
      = ∑ i, hA.eigenvalues hn i * inner ℝ (hA.eigenvectorBasis hn i) v ^ 2 := by
  rw [← (hA.eigenvectorBasis hn).sum_inner_mul_inner v (A v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : inner ℝ (hA.eigenvectorBasis hn i) (A v)
      = hA.eigenvalues hn i * inner ℝ (hA.eigenvectorBasis hn i) v := by
    rw [← hA (hA.eigenvectorBasis hn i) v, hA.apply_eigenvectorBasis hn i, inner_smul_left]
    simp
  rw [h, real_inner_comm v]; ring

/-- Existence of a nonzero vector orthogonal to `aᵢ` for `i > k` and to `bᵢ` for `i < k`. -/
lemma exists_ne_zero_orthogonal {n : ℕ} (hn : finrank ℝ E = n) (a b : Fin n → E) (k : Fin n) :
    ∃ v : E, v ≠ 0 ∧ (∀ i, k < i → inner ℝ (a i) v = 0) ∧ (∀ i, i < k → inner ℝ (b i) v = 0) := by
  classical
  let L : E →ₗ[ℝ] ({i : Fin n // i ≠ k} → ℝ) :=
    LinearMap.pi fun i => if k < i.1 then (innerSL ℝ (a i.1) : E →ₗ[ℝ] ℝ)
      else (innerSL ℝ (b i.1) : E →ₗ[ℝ] ℝ)
  have hcard : finrank ℝ ({i : Fin n // i ≠ k} → ℝ) < finrank ℝ E := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, hn]
    have : 0 < n := Fin.pos k
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hcard)
  have hL : ∀ i : {i : Fin n // i ≠ k}, L v i = 0 := fun i => by
    rw [LinearMap.mem_ker.mp hv]; rfl
  refine ⟨v, hv0, fun i hi => ?_, fun i hi => ?_⟩
  · have := hL ⟨i, hi.ne'⟩
    simpa [L, hi] using this
  · have := hL ⟨i, hi.ne⟩
    simpa [L, not_lt.mpr hi.le] using this

/-- **Eigenvalue comparison.** If `vᵀ A v ≤ c · vᵀ B v` for every `v` and `c ≥ 0`, then
`λ_k(A) ≤ c · λ_k(B)` for every index `k` (eigenvalues in decreasing order). -/
theorem eigenvalues_le_of_inner_le {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {n : ℕ} (hn : finrank ℝ E = n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, inner ℝ v (A v) ≤ c * inner ℝ v (B v)) (k : Fin n) :
    hA.eigenvalues hn k ≤ c * hB.eigenvalues hn k := by
  set a := hA.eigenvectorBasis hn
  set b := hB.eigenvectorBasis hn
  obtain ⟨v, hv0, ha, hb⟩ := exists_ne_zero_orthogonal hn a b k
  have hlo : hA.eigenvalues hn k * ‖v‖ ^ 2 ≤ inner ℝ v (A v) := by
    rw [inner_apply_eq_sum_eigenvalues hA hn, ← a.sum_sq_inner_right v, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases lt_or_ge k i with hki | hik
    · rw [ha i hki]; simp
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hik) (sq_nonneg _)
  have hup : inner ℝ v (B v) ≤ hB.eigenvalues hn k * ‖v‖ ^ 2 := by
    rw [inner_apply_eq_sum_eigenvalues hB hn, ← b.sum_sq_inner_right v, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases lt_or_ge i k with hik | hki
    · rw [hb i hik]; simp
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone hn hki) (sq_nonneg _)
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  have := hlo.trans ((h v).trans (mul_le_mul_of_nonneg_left hup hc))
  rw [← mul_assoc] at this
  exact le_of_mul_le_mul_right this hpos

/-- Loewner monotonicity of ordered eigenvalues (`A ⪯ B ⇒ λ_k(A) ≤ λ_k(B)`). -/
theorem eigenvalues_mono {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {n : ℕ} (hn : finrank ℝ E = n) (h : ∀ v, inner ℝ v (A v) ≤ inner ℝ v (B v)) (k : Fin n) :
    hA.eigenvalues hn k ≤ hB.eigenvalues hn k := by
  simpa using eigenvalues_le_of_inner_le hA hB hn zero_le_one (fun v => by simpa using h v) k

end

end EMA
