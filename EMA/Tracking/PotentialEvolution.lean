/-
Evolution and accumulation of the moving potential for a general schedule `β : ℕ → ℝ`
(appendix B, `prop:potential_evolution`).
-/
import EMA.Auxiliary.LinearRecursion
import EMA.Geometry.HistoricalPotential
import EMA.Tracking.Variational

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Id" => ContinuousLinearMap.id ℝ E

/-- Work of the moving centre `D_t = φ_t(w̃_t; H) - φ_{t-1}(w̃_t; H)`. -/
def centerWork (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (t : ℕ) : ℝ :=
  phi H w t (ema β w t) - quadPot H (w t) (ema β w t)

/-- One step of the tracking potential: `φ_T(w̃_{T+1}; H) = β_T² (φ_{T-1}(w̃_T; H) + D_T)`. -/
lemma trackPot_succ (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (T : ℕ) :
    quadPot H (w (T + 1)) (ema β w (T + 1))
      = β T ^ 2 * (quadPot H (w T) (ema β w T) + centerWork β H w T) := by
  have := fixed_center_contraction β H w T
  unfold phi at this
  rw [this, centerWork, phi]; ring

/-- One step of the budget: `(Q + φ)_{T+1} = β_T ((Q + φ)_T + D_T)` at the EMA iterate. -/
lemma budget_succ (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w : ℕ → E)
    (T : ℕ) :
    histPot β H w (T + 1) (ema β w (T + 1)) + quadPot H (w (T + 1)) (ema β w (T + 1))
      = β T * ((histPot β H w T (ema β w T) + quadPot H (w T) (ema β w T))
          + centerWork β H w T) := by
  rw [Qmin_recursion β hH, trackPot_succ, centerWork]
  ring

/-- `eq:retained_center_potential`: for `T₀ ≤ T`,
`φ_{T-1}(w̃_T; H) = β_{T₀:T}² φ_{T₀-1}(w̃_{T₀}; H) + ∑_{t=T₀}^{T-1} β_{t:T}² D_t`. -/
theorem energy_tracking (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    quadPot H (w T) (ema β w T)
      = retProd β T₀ T ^ 2 * quadPot H (w T₀) (ema β w T₀)
        + ∑ t ∈ Ico T₀ T, retProd β t T ^ 2 * centerWork β H w t := by
  have h := affine_recursion_unroll' (x := fun S => quadPot H (w S) (ema β w S))
    (d := centerWork β H w) (c := fun n => β n ^ 2) (fun n => trackPot_succ β H w n) hT
  simpa only [retProd, prod_pow] using h

/-- `eq:retained_online_potential`: for `T₀ ≤ T`,
`Q_T(w_T; H) = β_{T₀:T} Q_{T₀}(w_{T₀}; H) + ∑_{t=T₀}^{T-1} β_{t:T} D_t`. -/
theorem energy_budget (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w : ℕ → E)
    {T₀ T : ℕ} (hT : T₀ ≤ T) :
    histPot β H w T (w T)
      = retProd β T₀ T * histPot β H w T₀ (w T₀)
        + ∑ t ∈ Ico T₀ T, retProd β t T * centerWork β H w t := by
  have hQ : ∀ S, histPot β H w S (w S)
      = histPot β H w S (ema β w S) + quadPot H (w S) (ema β w S) := by
    intro S; rw [← histPot_online_sub_ema β hH]; ring
  have h := affine_recursion_unroll'
    (x := fun S => histPot β H w S (ema β w S) + quadPot H (w S) (ema β w S))
    (d := centerWork β H w) (c := β) (fun n => budget_succ β hH w n) hT
  simpa only [hQ, retProd] using h

/-- `eq:energy_dispersion`: for `T₀ ≤ T` and symmetric `H`,
`Q_T(w̃_T; H) = β_{T₀:T} (Q_{T₀}(w̃_{T₀}; H) + (1 - β_{T₀:T}) φ_{T₀-1}(w̃_{T₀}; H))
  + ∑_{t=T₀}^{T-1} β_{t:T} (1 - β_{t:T}) (φ_t(w̃_t; H) - φ_{t-1}(w̃_t; H))`. -/
theorem energy_dispersion (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    histPot β H w T (ema β w T)
      = retProd β T₀ T * (histPot β H w T₀ (ema β w T₀)
          + (1 - retProd β T₀ T) * quadPot H (w T₀) (ema β w T₀))
        + ∑ t ∈ Ico T₀ T, retProd β t T * (1 - retProd β t T)
            * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t)) := by
  have hB := affine_recursion_unroll'
    (x := fun S => histPot β H w S (ema β w S) + quadPot H (w S) (ema β w S))
    (d := centerWork β H w) (c := β) (fun n => budget_succ β hH w n) hT
  have hP := energy_tracking β H w hT
  have hsum : ∑ t ∈ Ico T₀ T, retProd β t T * (1 - retProd β t T)
        * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t))
      = ∑ t ∈ Ico T₀ T, retProd β t T * centerWork β H w t
        - ∑ t ∈ Ico T₀ T, retProd β t T ^ 2 * centerWork β H w t := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [centerWork]; ring
  rw [hsum]
  simp only [retProd] at hB hP ⊢
  linear_combination hB - hP

/-- **`prop:potential_evolution`** (appendix B, general schedule `β : ℕ → ℝ`). -/
theorem potential_evolution (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) :
    IsLeast (Set.range (histPot β Id w T)) (histMin β w T) ∧
    histMin β w T = ∑ t ∈ range T, (1 - β t) * retProd β t T * phi Id w t (ema β w t) ∧
    ∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ∀ T₀ : ℕ, T₀ ≤ T →
      histPot β H w T (ema β w T)
        = retProd β T₀ T * (histPot β H w T₀ (ema β w T₀)
            + (1 - retProd β T₀ T) * quadPot H (w T₀) (ema β w T₀))
          + ∑ t ∈ Ico T₀ T, retProd β t T * (1 - retProd β t T)
              * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t)) := by
  refine ⟨⟨⟨ema β w T, rfl⟩, ?_⟩, histPot_ema_closed_form β isSymmetric_id w T,
    fun H hH T₀ hT => energy_dispersion β hH w hT⟩
  rintro _ ⟨z, rfl⟩
  rw [histPot_eq_min_add β isSymmetric_id w T z, quadPot_id]
  unfold histMin
  have : 0 ≤ (1 / 2 : ℝ) * ‖z - ema β w T‖ ^ 2 := by positivity
  linarith

/-- Scalar work identity: `φ_t(w̃_t; H) - φ_{t-1}(w̃_t; H)
= α_t (w̃_t - w_t)ᵀ H u_t + (α_t² / 2) u_tᵀ H u_t` for symmetric `H`. -/
theorem potential_work {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (β : ℕ → ℝ) (w₀ : E)
    (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    centerWork β H (online w₀ α u) t
      = α t * inner ℝ (lag β (online w₀ α u) t) (H (u t))
        + (α t ^ 2 / 2) * inner ℝ (u t) (H (u t)) := by
  rw [centerWork, phi_shift hH]
  have := hH (lag β (online w₀ α u) t) (u t)
  simp only [ContinuousLinearMap.coe_coe, lag] at this
  have h2 : inner ℝ (u t) (H (ema β (online w₀ α u) t - online w₀ α u t))
      = inner ℝ (ema β (online w₀ α u) t - online w₀ α u t) (H (u t)) := by
    rw [real_inner_comm]; exact this
  rw [h2, lag]

/-- Identity-matrix, zero-restart tracking energy:
`‖w̃_T - w_T‖² = ∑_{t=0}^{T-1} β_{t:T}² (2 α_t ⟨w̃_t - w_t, u_t⟩ + α_t² ‖u_t‖²)`. -/
theorem tracking_energy (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    ‖lag β (online w₀ α u) T‖ ^ 2
      = ∑ t ∈ range T, retProd β t T ^ 2
          * (2 * α t * inner ℝ (lag β (online w₀ α u) t) (u t) + α t ^ 2 * ‖u t‖ ^ 2) := by
  have h := energy_tracking β Id (online w₀ α u) (Nat.zero_le T)
  rw [← Nat.Ico_zero_eq_range] at *
  have h0 : quadPot Id (online w₀ α u 0) (ema β (online w₀ α u) 0) = 0 := by
    simp [quadPot_self]
  rw [h0, mul_zero, zero_add, quadPot_id] at h
  have hl : ‖lag β (online w₀ α u) T‖ = ‖ema β (online w₀ α u) T - online w₀ α u T‖ := rfl
  rw [hl, show ‖ema β (online w₀ α u) T - online w₀ α u T‖ ^ 2
      = 2 * ((1 / 2) * ‖ema β (online w₀ α u) T - online w₀ α u T‖ ^ 2) by ring, h, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [potential_work isSymmetric_id]
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  ring

/-- `eq:compression_potential` for general `β_t ≠ 0`:
`c_T = ∑_{t=0}^{T-1} ((1 - β_t) / (2 β_t)) β_{t+1:T} ‖w̃_{t+1} - w_{t+1}‖²`. -/
theorem compression_potential {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) (w : ℕ → E) (T : ℕ) :
    histMin β w T
      = ∑ t ∈ range T, ((1 - β t) / (2 * β t)) * retProd β (t + 1) T * ‖lag β w (t + 1)‖ ^ 2 := by
  rw [histMin, histPot_ema_closed_form β isSymmetric_id]
  refine sum_congr rfl fun t ht => ?_
  have ht' : t < T := mem_range.mp ht
  rw [(potential_tracking hβ w t).1, retProd_succ_left β ht']
  field_simp [hβ t]

end

end EMA
