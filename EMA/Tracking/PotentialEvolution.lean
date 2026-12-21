/-
Evolution and accumulation of the moving potential (appendix B,
`prop:potential_evolution`) and the identities in its proof.

Notation: `w` is an arbitrary sequence in a real inner product space (the online trajectory is
the special case `w = online w₀ α u`; conversely every sequence is an online trajectory with
`α_t = 1`, `u_t = w_t - w_{t+1}`), `w̃ = ema β w`,
`φ_t(z;H) = phi H w t z`, `φ_{t-1}(z;H) = quadPot H (w t) z`,
`Q_T(z;H) = histPot β H w T z`, `c_T = histMin β w T = Q_T(w̃_T; I)`.
`centerWork β H w t = φ_t(w̃_t;H) - φ_{t-1}(w̃_t;H)` is the work of the moving centre.

* `energy_tracking`       : `eq:retained_center_potential`.
* `energy_budget`         : `eq:retained_online_potential`.
* `energy_dispersion`     : `eq:energy_dispersion`.
* `potential_evolution`   : **`prop:potential_evolution`**.
* `potential_work`        : the scalar work identity from (A.18) (first line).
* `tracking_energy`       : the identity-matrix, zero-restart case of (B.14).
* `compression_potential` : last line of `eq:compression_potential`.
-/
import EMA.Auxiliary.LinearRecursion
import EMA.Geometry.HistoricalPotential
import EMA.Tracking.Variational

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Id" => ContinuousLinearMap.id ℝ E

/-- Work of the moving centre `φ_t(w̃_t;H) - φ_{t-1}(w̃_t;H)`. -/
def centerWork (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (t : ℕ) : ℝ :=
  phi H w t (ema β w t) - quadPot H (w t) (ema β w t)

/-- One step of the tracking potential: `φ_T(w̃_{T+1};H) = β²(φ_{T-1}(w̃_T;H) + D_T)`. -/
lemma trackPot_succ (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (T : ℕ) :
    quadPot H (w (T + 1)) (ema β w (T + 1))
      = β ^ 2 * (quadPot H (w T) (ema β w T) + centerWork β H w T) := by
  have := fixed_center_contraction β H w T
  unfold phi at this
  rw [this, centerWork, phi]; ring

/-- One step of the budget: `(Q + φ)_{T+1} = β ((Q + φ)_T + D_T)` at the EMA iterate. -/
lemma budget_succ (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w : ℕ → E)
    (T : ℕ) :
    histPot β H w (T + 1) (ema β w (T + 1)) + quadPot H (w (T + 1)) (ema β w (T + 1))
      = β * ((histPot β H w T (ema β w T) + quadPot H (w T) (ema β w T))
          + centerWork β H w T) := by
  rw [Qmin_recursion β hH, trackPot_succ, centerWork]
  ring

/-- `eq:retained_center_potential`: for `T₀ ≤ T`,
`φ_{T-1}(w̃_T;H) = β^{2(T-T₀)} φ_{T₀-1}(w̃_{T₀};H) + ∑_{t=T₀}^{T-1} β^{2(T-t)} D_t`. -/
theorem energy_tracking (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    quadPot H (w T) (ema β w T)
      = β ^ (2 * (T - T₀)) * quadPot H (w T₀) (ema β w T₀)
        + ∑ t ∈ Ico T₀ T, β ^ (2 * (T - t)) * centerWork β H w t := by
  have := affine_recursion_unroll' (x := fun T => quadPot H (w T) (ema β w T))
    (d := centerWork β H w) (c := β ^ 2) (fun n => trackPot_succ β H w n) hT
  simpa only [← pow_mul] using this

/-- `eq:retained_online_potential`: for `T₀ ≤ T`,
`Q_T(w_T;H) = β^{T-T₀} Q_{T₀}(w_{T₀};H) + ∑_{t=T₀}^{T-1} β^{T-t} D_t` (symmetric `H`). -/
theorem energy_budget (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w : ℕ → E)
    {T₀ T : ℕ} (hT : T₀ ≤ T) :
    histPot β H w T (w T)
      = β ^ (T - T₀) * histPot β H w T₀ (w T₀)
        + ∑ t ∈ Ico T₀ T, β ^ (T - t) * centerWork β H w t := by
  have hQ : ∀ S, histPot β H w S (w S)
      = histPot β H w S (ema β w S) + quadPot H (w S) (ema β w S) := by
    intro S; rw [← histPot_online_sub_ema β hH]; ring
  have := affine_recursion_unroll' (x := fun S => histPot β H w S (ema β w S)
      + quadPot H (w S) (ema β w S)) (d := centerWork β H w) (c := β)
    (fun n => budget_succ β hH w n) hT
  simpa only [hQ] using this

/-- `eq:energy_dispersion`: for `T₀ ≤ T` and symmetric `H`,
`Q_T(w̃_T;H) = β^{T-T₀}(Q_{T₀}(w̃_{T₀};H) + (1-β^{T-T₀}) φ_{T₀-1}(w̃_{T₀};H))
  + ∑_{t=T₀}^{T-1} β^{T-t}(1-β^{T-t})(φ_t(w̃_t;H) - φ_{t-1}(w̃_t;H))`. -/
theorem energy_dispersion (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    histPot β H w T (ema β w T)
      = β ^ (T - T₀) * (histPot β H w T₀ (ema β w T₀)
          + (1 - β ^ (T - T₀)) * quadPot H (w T₀) (ema β w T₀))
        + ∑ t ∈ Ico T₀ T, β ^ (T - t) * (1 - β ^ (T - t))
            * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t)) := by
  have hB := affine_recursion_unroll' (x := fun S => histPot β H w S (ema β w S)
      + quadPot H (w S) (ema β w S)) (d := centerWork β H w) (c := β)
    (fun n => budget_succ β hH w n) hT
  have hP := energy_tracking β H w hT
  have hsplit : ∀ m : ℕ, β ^ (2 * m) = β ^ m * β ^ m := by
    intro m; rw [two_mul, pow_add]
  simp only [hsplit] at hP
  have hsum : ∑ t ∈ Ico T₀ T, β ^ (T - t) * (1 - β ^ (T - t))
        * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t))
      = ∑ t ∈ Ico T₀ T, β ^ (T - t) * centerWork β H w t
        - ∑ t ∈ Ico T₀ T, β ^ (T - t) * β ^ (T - t) * centerWork β H w t := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [centerWork]; ring
  rw [hsum]
  linear_combination hB - hP

/-- **`prop:potential_evolution`** (appendix B). For every real `β`, every sequence `w`, and
every `T ≥ 0`, writing `c_T = Q_T(w̃_T)`:
(1) `c_T = min_z Q_T(z)` (the minimum is attained at `w̃_T`);
(2) `c_T = (1-β) ∑_{t=0}^{T-1} β^{T-t} φ_t(w̃_t)`;
(3) `eq:energy_dispersion` for every symmetric `H` and every `0 ≤ T₀ ≤ T`. -/
theorem potential_evolution (β : ℝ) (w : ℕ → E) (T : ℕ) :
    IsLeast (Set.range (histPot β Id w T)) (histMin β w T) ∧
    histMin β w T = (1 - β) * ∑ t ∈ range T, β ^ (T - t) * phi Id w t (ema β w t) ∧
    ∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ∀ T₀ : ℕ, T₀ ≤ T →
      histPot β H w T (ema β w T)
        = β ^ (T - T₀) * (histPot β H w T₀ (ema β w T₀)
            + (1 - β ^ (T - T₀)) * quadPot H (w T₀) (ema β w T₀))
          + ∑ t ∈ Ico T₀ T, β ^ (T - t) * (1 - β ^ (T - t))
              * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t)) := by
  refine ⟨⟨⟨ema β w T, rfl⟩, ?_⟩, histPot_ema_closed_form β isSymmetric_id w T,
    fun H hH T₀ hT => energy_dispersion β hH w hT⟩
  rintro _ ⟨z, rfl⟩
  rw [histPot_eq_min_add β isSymmetric_id w T z, quadPot_id]
  unfold histMin
  have : 0 ≤ (1 / 2 : ℝ) * ‖z - ema β w T‖ ^ 2 := by positivity
  linarith

/-- the scalar work identity from (A.18) (first line): `φ_t(w̃_t;H) - φ_{t-1}(w̃_t;H)
= α_t (w̃_t - w_t)ᵀ H u_t + (α_t²/2) u_tᵀ H u_t` for symmetric `H`. -/
theorem potential_work {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (β : ℝ) (w₀ : E)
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

/-- the identity-matrix, zero-restart case of (B.14): `‖w̃_T - w_T‖² = ∑_{t=0}^{T-1} β^{2(T-t)}
(2 α_t ⟨w̃_t - w_t, u_t⟩ + α_t² ‖u_t‖²)`. -/
theorem tracking_energy (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    ‖lag β (online w₀ α u) T‖ ^ 2
      = ∑ t ∈ range T, β ^ (2 * (T - t))
          * (2 * α t * inner ℝ (lag β (online w₀ α u) t) (u t) + α t ^ 2 * ‖u t‖ ^ 2) := by
  have h := energy_tracking β Id (online w₀ α u) (Nat.zero_le T)
  rw [Nat.sub_zero, ← Nat.Ico_zero_eq_range] at *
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

/-- `eq:compression_potential` (last equality), for `β ≠ 0`:
`c_T = (1-β)/(2β) ∑_{t=1}^{T} β^{T-t} ‖w̃_t - w_t‖²` (the sum is indexed by `t+1`, `t < T`). -/
theorem compression_potential {β : ℝ} (hβ : β ≠ 0) (w : ℕ → E) (T : ℕ) :
    histMin β w T
      = (1 - β) / (2 * β) * ∑ t ∈ range T, β ^ (T - (t + 1)) * ‖lag β w (t + 1)‖ ^ 2 := by
  rw [histMin, histPot_ema_closed_form β isSymmetric_id, mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  rw [(potential_tracking hβ w t).1, show T - t = (T - (t + 1)) + 1 by omega, pow_succ]
  field_simp

end

end EMA
