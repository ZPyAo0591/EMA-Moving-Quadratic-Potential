/-
Material claims from the proof of `thm:geometry_energy` and boundary cases (appendix C).
None of these is counted as a separate inventory result.

* `geometry_pairwise` : `eq:geometry_pairwise`, `Σ_T = ½ ∑_{i,j} q_{T,i} q_{T,j} (w_i - w_j)(w_i - w_j)ᵀ`.
* `geometry_terminal` : `eq:geometry_terminal`, `(w̃_T - w_T)(w̃_T - w_T)ᵀ ⪯ β/(1-β) Σ_T`.
* `trace_histCov`, `trace_updateEnergy`, `geometry_energy_trace` : `tr Σ_T = 2 c_T`,
  `tr E_T = (1-β) ∑ α_t² β^{T-t} ‖u_t‖²` and `eq:geometry_energy_trace`.
* `histMin_le_energy` : the last line of `eq:predictive_update_bound` (divided by `M(x)`).
* Boundary cases: `geometry_T_one` (`Σ_1 = E_1`), `histCov_eq_zero_of_updateEnergy_eq_zero`
  (vanishing energy), `spectral_roots_T_one` (`cos θ_1 = √β/2`, `cos θ'_1 = -√β/2`, both
  spectral constants equal `1`), `spectral_roots_distinct` (`θ_T < θ'_T`).
-/
import EMA.Geometry.GeometryEnergy

namespace EMA

open Finset Real

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `eq:geometry_pairwise` (any `β`). -/
theorem geometry_pairwise (β : ℝ) (w : ℕ → E) (T : ℕ) :
    histCov β w T = (1 / 2 : ℝ) • ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      (weight β T i * weight β T j) • outer (w i - w j) := by
  have h := weighted_pairwise (range (T + 1)) (weight β T) w (weight_sum β T)
  rw [← ema_eq_weighted β w T] at h
  exact h

/-- `eq:geometry_terminal` (`0 < β < 1`, every `T`). -/
theorem geometry_terminal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℕ → E) (T : ℕ) :
    outer (lag β w T) ≤ (β / (1 - β)) • histCov β w T := by
  rw [loewner_le_iff (isSymm_outer _) (isSymm_smul _ (isSymm_histCov _ _ _))]
  intro v
  rw [_root_.smul_apply, inner_smul_right, inner_outer_self, inner_histCov_lag hβ0.ne']
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have h1 : β ^ (T - T) * inner ℝ v (lag β w T) ^ 2
        ≤ ∑ t ∈ Icc 1 T, β ^ (T - t) * inner ℝ v (lag β w t) ^ 2 :=
      single_le_sum (f := fun t => β ^ (T - t) * inner ℝ v (lag β w t) ^ 2)
        (fun _ _ => by positivity) (mem_Icc.mpr ⟨hT, le_rfl⟩)
    rw [Nat.sub_self, pow_zero, one_mul] at h1
    have h2 : β / (1 - β) * ((1 - β) / β) = 1 := by
      field_simp [(by linarith : (1 - β) ≠ 0), hβ0.ne']
    calc inner ℝ v (lag β w T) ^ 2 = β / (1 - β) * ((1 - β) / β) * inner ℝ v (lag β w T) ^ 2 := by
          rw [h2, one_mul]
      _ ≤ β / (1 - β) * ((1 - β) / β * ∑ t ∈ Icc 1 T, β ^ (T - t) * inner ℝ v (lag β w t) ^ 2) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ0.le (by linarith))
          exact mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hβ0.le)

/-- Boundary case `T = 1`: `Σ_1 = E_1` (`β ≠ 0`). -/
theorem geometry_T_one {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) :
    histCov β (online w₀ α u) 1 = updateEnergy β α u 1 := by
  rw [geometry_tracking hβ, updateEnergy]
  have hl : lag β (online w₀ α u) 1 = (β * α 0) • u 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lag_online_succ, lag_zero, zero_add, smul_smul]
  simp only [Icc_self, sum_singleton, Nat.sub_self, pow_zero, range_one, hl,
    outer_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- Vanishing energy: `E_T = 0 ⇒ Σ_T = 0` (`0 < β < 1`, every `T`). -/
theorem histCov_eq_zero_of_updateEnergy_eq_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E)
    (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (h : updateEnergy β α u T = 0) :
    histCov β (online w₀ α u) T = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact histCov_zero β _
  · obtain ⟨hlo, hup⟩ := geometry_energy_bounds hβ0 hβ1 w₀ α u hT
    rw [h, smul_zero] at hlo hup
    exact le_antisymm hup hlo

/-- Boundary case `T = 1`: `cos θ_1 = √β/2`, so `1 + β - 2√β cos θ_1 = 1`. -/
theorem spectral_root_T_one {β : ℝ} (hβ0 : 0 ≤ β) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (π / (2 * ((1 : ℕ) : ℝ) + 1)) (π / ((1 : ℕ) + 1)))
    (hroot : sin ((((1 : ℕ) : ℝ) + 1) * θ) - √β * sin (((1 : ℕ) : ℝ) * θ) = 0) :
    cos θ = √β / 2 ∧ 1 + β - 2 * √β * cos θ = 1 := by
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ.1
  have hθπ : θ < π := lt_trans hθ.2 (by push_cast; linarith [pi_pos])
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  push_cast at hroot
  rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, sin_two_mul, one_mul] at hroot
  have hc : cos θ = √β / 2 := by
    have : sin θ * (2 * cos θ - √β) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hs.ne'
    linarith
  refine ⟨hc, ?_⟩
  rw [hc]
  have := sq_sqrt hβ0
  nlinarith

/-- Boundary case `T = 1`: `cos θ'_1 = -√β/2`, so `1 + β + 2√β cos θ'_1 = 1`. -/
theorem spectral_root'_T_one {β : ℝ} (hβ0 : 0 ≤ β) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (π / (((1 : ℕ) : ℝ) + 1)) (2 * π / (2 * ((1 : ℕ) : ℝ) + 1)))
    (hroot : sin ((((1 : ℕ) : ℝ) + 1) * θ) + √β * sin (((1 : ℕ) : ℝ) * θ) = 0) :
    cos θ = -(√β / 2) ∧ 1 + β + 2 * √β * cos θ = 1 := by
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ.1
  have hθπ : θ < π := lt_trans hθ.2 (by push_cast; linarith [pi_pos])
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  push_cast at hroot
  rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, sin_two_mul, one_mul] at hroot
  have hc : cos θ = -(√β / 2) := by
    have : sin θ * (2 * cos θ + √β) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hs.ne'
    linarith
  refine ⟨hc, ?_⟩
  rw [hc]
  have := sq_sqrt hβ0
  nlinarith

/-- The two spectral roots are distinct: `θ_T < θ'_T`. -/
theorem spectral_roots_distinct {T : ℕ} {θ θ' : ℝ}
    (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)))
    (hθ' : θ' ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1))) : θ < θ' :=
  hθ.2.trans hθ'.1

section Trace

variable [FiniteDimensional ℝ E]

lemma trace_le_of_loewner {A B : E →L[ℝ] E} (hA : IsSymm A) (hB : IsSymm B) (h : A ≤ B) :
    LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) ≤ LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) := by
  rw [loewner_le_iff hA hB] at h
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact sum_le_sum fun i _ => h _

/-- `tr Σ_T = 2 c_T`. -/
theorem trace_histCov (β : ℝ) (w : ℕ → E) (T : ℕ) :
    LinearMap.trace ℝ E (histCov β w T : E →ₗ[ℝ] E) = 2 * histMin β w T := by
  have h := histPot_ema_eq_trace β (ContinuousLinearMap.id ℝ E) w T
  rw [ContinuousLinearMap.id_comp] at h
  unfold histMin
  rw [h]; ring

/-- `tr E_T = (1-β) ∑_{t<T} α_t² β^{T-t} ‖u_t‖²`. -/
theorem trace_updateEnergy (β : ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    LinearMap.trace ℝ E (updateEnergy β α u T : E →ₗ[ℝ] E)
      = (1 - β) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2 := by
  have h := trace_comp_sum_smul_outer (ContinuousLinearMap.id ℝ E) (range T)
    (fun t => α t ^ 2 * β ^ (T - t)) u
  rw [ContinuousLinearMap.id_comp] at h
  rw [updateEnergy, ContinuousLinearMap.toLinearMap_smul, map_smul, h, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- `eq:geometry_energy_trace`. -/
theorem geometry_energy_trace {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    (1 - β) / (1 + √β) ^ 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2
        ≤ LinearMap.trace ℝ E (histCov β (online w₀ α u) T : E →ₗ[ℝ] E) ∧
      LinearMap.trace ℝ E (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
        ≤ (1 - β) / (1 - √β) ^ 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2 := by
  obtain ⟨hlo, hup⟩ := geometry_energy_bounds hβ0 hβ1 w₀ α u hT
  have t1 := trace_le_of_loewner (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))
    (isSymm_histCov _ _ _) hlo
  have t2 := trace_le_of_loewner (isSymm_histCov _ _ _)
    (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) hup
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_updateEnergy, smul_eq_mul] at t1 t2
  constructor
  · calc _ = ((1 + √β) ^ 2)⁻¹ * ((1 - β) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2) := by
          ring
      _ ≤ _ := t1
  · calc _ ≤ ((1 - √β) ^ 2)⁻¹ * ((1 - β) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2) := t2
      _ = _ := by ring

/-- `c_T ≤ (1-β)/(2(1-√β)²) ∑_{t<T} α_t² β^{T-t} ‖u_t‖²` (last line of
`eq:predictive_update_bound`, without the factor `M(x) ≥ 0`). -/
theorem histMin_le_energy {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    histMin β (online w₀ α u) T
      ≤ (1 - β) / (2 * (1 - √β) ^ 2) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ‖u t‖ ^ 2 := by
  have h := (geometry_energy_trace hβ0 hβ1 w₀ α u hT).2
  rw [trace_histCov] at h
  have : (1 - β) / (2 * (1 - √β) ^ 2) = (1 / 2) * ((1 - β) / (1 - √β) ^ 2) := by
    rw [mul_comm 2, ← div_div]; ring
  rw [this, mul_assoc]
  linarith

end Trace

end

end EMA
