/-
Eigenvalue form of `thm:geometry_energy` (appendix C, proof remark "By the Courant–Fischer
theorem and `eq:geometry_energy_bounds`"):

  `λ_k(E_T)/(1+√β)² ≤ λ_k(Σ_T) ≤ λ_k(E_T)/(1-√β)²`, `1 ≤ k ≤ d`,

with eigenvalues ordered decreasingly. Lean indexes `k : Fin d` (`k = 0` is the paper's
`k = 1`), `d = finrank ℝ E`. The spectral (θ-root) constants give the analogous sharper
eigenvalue bounds (`geometry_spectral_eigenvalues`).
-/
import EMA.Auxiliary.EigenvalueComparison
import EMA.Geometry.GeometryEnergy

namespace EMA

open Finset Module Real

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Generic: a two-sided Loewner sandwich `a⁻¹ E ⪯ Σ ⪯ b⁻¹ E` (`a, b > 0`) gives
`λ_k(E)/a ≤ λ_k(Σ) ≤ λ_k(E)/b`. -/
theorem eigenvalues_sandwich {S F : E →L[ℝ] E} (hS : IsSymm S) (hF : IsSymm F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlo : a⁻¹ • F ≤ S) (hup : S ≤ b⁻¹ • F) {d : ℕ}
    (hd : finrank ℝ E = d) (k : Fin d) :
    LinearMap.IsSymmetric.eigenvalues hF hd k / a ≤ LinearMap.IsSymmetric.eigenvalues hS hd k ∧
      LinearMap.IsSymmetric.eigenvalues hS hd k ≤ LinearMap.IsSymmetric.eigenvalues hF hd k / b := by
  rw [loewner_le_iff (isSymm_smul _ hF) hS] at hlo
  rw [loewner_le_iff hS (isSymm_smul _ hF)] at hup
  constructor
  · have h := eigenvalues_le_of_inner_le hF hS hd ha.le (fun v => by
      have := hlo v
      simp only [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.coe_coe] at this ⊢
      rw [inv_mul_le_iff₀ ha] at this
      exact this) k
    rw [div_le_iff₀ ha, mul_comm]
    exact h
  · have h := eigenvalues_le_of_inner_le hS hF hd (inv_nonneg.mpr hb.le) (fun v => by
      have := hup v
      simp only [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.coe_coe] at this ⊢
      exact this) k
    rw [div_eq_inv_mul]
    exact h

/-- **Eigenvalue corollary of `thm:geometry_energy`** (Courant–Fischer step):
for `0 < β < 1`, `T ≥ 1`, any `w₀`, real `α_t`, updates `u_t`, and every `k` (decreasing order),
`λ_k(E_T)/(1+√β)² ≤ λ_k(Σ_T) ≤ λ_k(E_T)/(1-√β)²`. -/
theorem geometry_eigenvalue_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) {d : ℕ} (hd : finrank ℝ E = d) (k : Fin d) :
    LinearMap.IsSymmetric.eigenvalues (isSymm_updateEnergy β α u T) hd k / (1 + √β) ^ 2
        ≤ LinearMap.IsSymmetric.eigenvalues (isSymm_histCov β (online w₀ α u) T) hd k ∧
      LinearMap.IsSymmetric.eigenvalues (isSymm_histCov β (online w₀ α u) T) hd k
        ≤ LinearMap.IsSymmetric.eigenvalues (isSymm_updateEnergy β α u T) hd k / (1 - √β) ^ 2 := by
  obtain ⟨hlo, hup⟩ := geometry_energy_bounds hβ0 hβ1 w₀ α u hT
  have hb1 := sqrt_lt_one_of_lt hβ0 hβ1
  exact eigenvalues_sandwich (isSymm_histCov _ _ _) (isSymm_updateEnergy _ _ _ _)
    (by positivity) (pow_pos (by linarith) 2) hlo hup hd k

/-- Sharper eigenvalue bounds with the spectral constants of `eq:geometry_spectral`:
`λ_k(E_T)/(1+β+2√β cos θ'_T) ≤ λ_k(Σ_T) ≤ λ_k(E_T)/(1+β-2√β cos θ_T)`. -/
theorem geometry_spectral_eigenvalues {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E)
    (α : ℕ → ℝ) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0)
    (hθ' : θ' ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)))
    (hroot' : sin ((T + 1) * θ') + √β * sin (T * θ') = 0)
    {d : ℕ} (hd : finrank ℝ E = d) (k : Fin d) :
    LinearMap.IsSymmetric.eigenvalues (isSymm_updateEnergy β α u T) hd k
          / (1 + β + 2 * √β * cos θ')
        ≤ LinearMap.IsSymmetric.eigenvalues (isSymm_histCov β (online w₀ α u) T) hd k ∧
      LinearMap.IsSymmetric.eigenvalues (isSymm_histCov β (online w₀ α u) T) hd k
        ≤ LinearMap.IsSymmetric.eigenvalues (isSymm_updateEnergy β α u T) hd k
          / (1 + β - 2 * √β * cos θ) := by
  have hup := geometry_spectral_upper hβ0 hβ1 w₀ α u hT (root_mem_Ioo_zero hT hθ) hroot
  have hlo := geometry_spectral_lower hβ0 hβ1 w₀ α u hT (root'_mem_Ioo_zero hT hθ') hroot'
  have hk := spec_const_pos hβ0 hβ1 (cos_le_one θ)
  have hk' : 0 < 1 + β + 2 * √β * cos θ' := by
    have := spec_const_pos hβ0 hβ1 (c := -cos θ') (by linarith [neg_one_le_cos θ']); linarith
  exact eigenvalues_sandwich (isSymm_histCov _ _ _) (isSymm_updateEnergy _ _ _ _) hk' hk hlo hup
    hd k

end

end EMA
