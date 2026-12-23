/-
Eigenvalue form of `thm:geometry_energy` (appendix C, Courant–Fischer step) for a general
deterministic schedule `β : ℕ → ℝ`:
  `m_T λ_k(E_T) ≤ λ_k(Σ_T) ≤ M_T λ_k(E_T)` for every `k` (decreasing order).
-/
import EMA.Auxiliary.EigenvalueComparison
import EMA.Geometry.GeometryEnergy

namespace EMA

open Finset Module Real

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Generic: a two-sided Loewner sandwich `c₁ F ⪯ S ⪯ c₂ F` (`c₁, c₂ ≥ 0`) gives
`c₁ λ_k(F) ≤ λ_k(S) ≤ c₂ λ_k(F)`. -/
theorem eigenvalues_sandwich {S F : E →L[ℝ] E} (hS : IsSymm S) (hF : IsSymm F) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hlo : c₁ • F ≤ S) (hup : S ≤ c₂ • F) {d : ℕ}
    (hd : finrank ℝ E = d) (k : Fin d) :
    c₁ * LinearMap.IsSymmetric.eigenvalues hF hd k ≤ LinearMap.IsSymmetric.eigenvalues hS hd k ∧
      LinearMap.IsSymmetric.eigenvalues hS hd k ≤ c₂ * LinearMap.IsSymmetric.eigenvalues hF hd k := by
  rw [loewner_le_iff (isSymm_smul _ hF) hS] at hlo
  rw [loewner_le_iff hS (isSymm_smul _ hF)] at hup
  constructor
  · have h := eigenvalues_le_of_inner_le hF hS hd (inv_nonneg.mpr hc₁.le) (fun v => by
      have := hlo v
      simp only [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.coe_coe] at this ⊢
      rwa [le_inv_mul_iff₀ hc₁]) k
    rwa [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm] at h
  · exact eigenvalues_le_of_inner_le hS hF hd hc₂ (fun v => by
      have := hup v
      simpa only [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.coe_coe] using this) k

/-- **Eigenvalue corollary of `thm:geometry_energy`** for a general schedule `β_t ∈ (0, 1)`:
`m_T λ_k(E_T) ≤ λ_k(Σ_T) ≤ M_T λ_k(E_T)` for every `k` (decreasing order). -/
theorem geometry_eigenvalue_bounds {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) {d : ℕ} (hd : finrank ℝ E = d)
    (k : Fin d) :
    specLower β T hT * LinearMap.IsSymmetric.eigenvalues (isSymm_updateEnergy β α u T) hd k
        ≤ LinearMap.IsSymmetric.eigenvalues (isSymm_histCov β (online w₀ α u) T) hd k ∧
      LinearMap.IsSymmetric.eigenvalues (isSymm_histCov β (online w₀ α u) T) hd k
        ≤ specUpper β T hT * LinearMap.IsSymmetric.eigenvalues (isSymm_updateEnergy β α u T) hd k := by
  obtain ⟨hlo, hup⟩ := geometry_spectral_bounds hβ0 hβ1 w₀ α u hT
  exact eigenvalues_sandwich (isSymm_histCov _ _ _) (isSymm_updateEnergy _ _ _ _)
    (specLower_pos hβ0 hβ1 hT) (specUpper_pos hβ0 hβ1 hT).le hlo hup hd k

end

end EMA
