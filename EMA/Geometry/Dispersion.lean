/-
Auxiliary identities, trace bounds, and boundary cases from the proof of `thm:geometry_energy`
(appendix C) for a general deterministic schedule `β : ℕ → ℝ`.

* `geometry_pairwise` : `Σ_T = ½ ∑_{i,j} q_{T,i} q_{T,j} (w_i - w_j)(w_i - w_j)ᵀ`.
* `geometry_terminal` : `eq:geometry_terminal`, `(w̃_T - w_T)(w̃_T - w_T)ᵀ ⪯ β_{T-1}/(1-β_{T-1}) Σ_T`.
* `geometry_T_one`, `specUpper_T_one`, `specLower_T_one` : boundary case `T = 1` (`Σ_1 = E_1`,
  `m_1 = M_1 = 1`).
* `histCov_eq_zero_of_updateEnergy_eq_zero` : vanishing energy `E_T = 0 ⇒ Σ_T = 0`.
* `trace_histCov`, `trace_updateEnergy`, `geometry_energy_trace`, `histMin_le_energy` :
  `tr Σ_T = 2 c_T`, `tr E_T = ∑ α_t² (1-β_t) β_{t:T} ‖u_t‖²`, and `eq:geometry_energy_trace`.
-/
import EMA.Geometry.GeometryEnergy

namespace EMA

open Finset Real
open scoped Matrix

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- EMA specialization of the pairwise covariance identity (any schedule `β`). -/
theorem geometry_pairwise (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) :
    histCov β w T = (1 / 2 : ℝ) • ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      (weight β T i * weight β T j) • outer (w i - w j) := by
  have h := weighted_pairwise (range (T + 1)) (weight β T) w (weight_sum β T)
  rw [← ema_eq_weighted β w T] at h
  exact h

/-- `eq:geometry_terminal` (`β_t ∈ (0, 1)`, `T ≥ 1`):
`e_T e_Tᵀ ⪯ (β_{T-1} / (1 - β_{T-1})) Σ_T`. -/
theorem geometry_terminal {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    outer (lag β w T) ≤ (β (T - 1) / (1 - β (T - 1))) • histCov β w T := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [loewner_le_iff (isSymm_outer _) (isSymm_smul _ (isSymm_histCov _ _ _))]
  intro v
  rw [_root_.smul_apply, inner_smul_right, inner_outer_self,
    inner_histCov_lag (fun t => (hβ0 t).ne')]
  have h1 : lagWeight β (T' + 1) T' * inner ℝ v (lag β w (T' + 1)) ^ 2
      ≤ ∑ t ∈ range (T' + 1), lagWeight β (T' + 1) t * inner ℝ v (lag β w (t + 1)) ^ 2 :=
    single_le_sum (f := fun t => lagWeight β (T' + 1) t * inner ℝ v (lag β w (t + 1)) ^ 2)
      (fun t _ => mul_nonneg (lagWeight_pos hβ0 hβ1 (T' + 1) t).le (sq_nonneg _))
      (mem_range.mpr (Nat.lt_succ_self T'))
  rw [lagWeight_last] at h1
  have hb0 : 0 < β T' := hβ0 T'
  have h1b : 0 < 1 - β T' := sub_pos.mpr (hβ1 T')
  have h2 : β T' / (1 - β T') * ((1 - β T') / β T') = 1 := by
    field_simp [hb0.ne', h1b.ne']
  calc inner ℝ v (lag β w (T' + 1)) ^ 2
      = β T' / (1 - β T') * ((1 - β T') / β T' * inner ℝ v (lag β w (T' + 1)) ^ 2) := by
          rw [← mul_assoc, h2, one_mul]
    _ ≤ β T' / (1 - β T') * ∑ t ∈ range (T' + 1),
          lagWeight β (T' + 1) t * inner ℝ v (lag β w (t + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hb0.le h1b.le)

/-- Boundary case `T = 1`: `Σ_1 = E_1` (`β_t ≠ 0`). -/
theorem geometry_T_one {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) :
    histCov β (online w₀ α u) 1 = updateEnergy β α u 1 := by
  rw [geometry_tracking hβ, updateEnergy]
  have hl : lag β (online w₀ α u) 1 = (β 0 * α 0) • u 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lag_online_succ, lag_zero, zero_add, smul_smul]
  simp only [range_one, sum_singleton, lagWeight_last, retProd_step, hl, outer_smul, smul_smul]
  congr 1
  have hb0 : β 0 ≠ 0 := hβ 0
  calc (1 - β 0) / β 0 * (β 0 * α 0) ^ 2
      = (1 - β 0) * (β 0 / β 0) * (α 0 ^ 2 * β 0) := by ring
    _ = α 0 ^ 2 * (1 - β 0) * β 0 := by rw [div_self hb0]; ring

/-- Vanishing energy: `E_T = 0 ⇒ Σ_T = 0` (`β_t ∈ (0, 1)`, every `T`). -/
theorem histCov_eq_zero_of_updateEnergy_eq_zero {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ)
    (h : updateEnergy β α u T = 0) :
    histCov β (online w₀ α u) T = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact histCov_zero β _
  · obtain ⟨hlo, hup⟩ := geometry_spectral_bounds hβ0 hβ1 w₀ α u hT
    rw [h, smul_zero] at hlo hup
    exact le_antisymm hup hlo

lemma normKernelLin_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    normKernelLin β 1 y = y := by
  have hk : normKernel β 1 0 0 = 1 := by
    have hpos : 0 < (1 - β 0) * β 0 := mul_pos (sub_pos.mpr (hβ1 0)) (hβ0 0)
    unfold normKernel histKernel
    simp only [min_self, max_self, retProd_step]
    rw [Real.sqrt_mul_self hpos.le, mul_comm (β 0) (1 - β 0), div_self hpos.ne']
  ext i
  fin_cases i
  change (normKernelMat β 1 *ᵥ (⇑y)) 0 = y.ofLp 0
  simp [Matrix.mulVec, dotProduct, normKernelMat, hk]

/-- Boundary case `T = 1`: `M_1 = 1`. -/
theorem specUpper_T_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) :
    specUpper β 1 (by omega) = 1 := by
  set hS := normKernelLin_isSymmetric β 1
  set e := hS.eigenvectorBasis finrank_euclideanSpace_fin ⟨0, by omega⟩
  have he1 : ‖e‖ = 1 :=
    (hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 ⟨0, by omega⟩
  have h1 : inner ℝ e (normKernelLin β 1 e) = specUpper β 1 (by omega) := by
    rw [hS.apply_eigenvectorBasis finrank_euclideanSpace_fin ⟨0, by omega⟩, inner_smul_right,
      real_inner_self_eq_norm_sq, he1, one_pow, mul_one]
    simp [specUpper]
  rw [← h1, normKernelLin_one hβ0 hβ1 e, real_inner_self_eq_norm_sq, he1, one_pow]

/-- Boundary case `T = 1`: `m_1 = 1`. -/
theorem specLower_T_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) :
    specLower β 1 (by omega) = 1 :=
  specUpper_T_one hβ0 hβ1

section Trace

variable [FiniteDimensional ℝ E]

lemma trace_le_of_loewner {A B : E →L[ℝ] E} (hA : IsSymm A) (hB : IsSymm B) (h : A ≤ B) :
    LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) ≤ LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) := by
  rw [loewner_le_iff hA hB] at h
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact sum_le_sum fun i _ => h _

/-- `tr Σ_T = 2 c_T`. -/
theorem trace_histCov (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) :
    LinearMap.trace ℝ E (histCov β w T : E →ₗ[ℝ] E) = 2 * histMin β w T := by
  have h := histPot_ema_eq_trace β (ContinuousLinearMap.id ℝ E) w T
  rw [ContinuousLinearMap.id_comp] at h
  unfold histMin
  rw [h]; ring

/-- `tr E_T = ∑_{t<T} α_t² (1 - β_t) β_{t:T} ‖u_t‖²`. -/
theorem trace_updateEnergy (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    LinearMap.trace ℝ E (updateEnergy β α u T : E →ₗ[ℝ] E)
      = ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ‖u t‖ ^ 2 := by
  have h := trace_comp_sum_smul_outer (ContinuousLinearMap.id ℝ E) (range T)
    (fun t => α t ^ 2 * (1 - β t) * retProd β t T) u
  rw [ContinuousLinearMap.id_comp] at h
  rw [updateEnergy, h]
  refine sum_congr rfl fun t _ => ?_
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- `eq:geometry_energy_trace`: `m_T tr(E_T) ≤ tr(Σ_T) ≤ M_T tr(E_T)`. -/
theorem geometry_energy_trace {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    specLower β T hT * (∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ‖u t‖ ^ 2)
        ≤ LinearMap.trace ℝ E (histCov β (online w₀ α u) T : E →ₗ[ℝ] E) ∧
      LinearMap.trace ℝ E (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
        ≤ specUpper β T hT * (∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ‖u t‖ ^ 2) := by
  obtain ⟨hlo, hup⟩ := geometry_spectral_bounds hβ0 hβ1 w₀ α u hT
  have t1 := trace_le_of_loewner (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))
    (isSymm_histCov _ _ _) hlo
  have t2 := trace_le_of_loewner (isSymm_histCov _ _ _)
    (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) hup
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_updateEnergy, smul_eq_mul] at t1 t2
  exact ⟨t1, t2⟩

/-- `c_T ≤ (M_T / 2) ∑_{t<T} α_t² (1 - β_t) β_{t:T} ‖u_t‖²`. -/
theorem histMin_le_energy {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    histMin β (online w₀ α u) T
      ≤ (specUpper β T hT / 2)
          * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ‖u t‖ ^ 2 := by
  have h := (geometry_energy_trace hβ0 hβ1 w₀ α u hT).2
  rw [trace_histCov] at h
  linarith

end Trace

end

end EMA
