/-
The spectral roots of `thm:geometry_energy` (appendix C).

For `T ≥ 1` and `0 < b < 1` (with `b = √β`):
* `θ_T ∈ (π/(2T+1), π/(T+1))` is the unique root of `sin((T+1)θ) - b sin(Tθ) = 0` there;
* `θ'_T ∈ (π/(T+1), 2π/(2T+1))` is the unique root of `sin((T+1)θ) + b sin(Tθ) = 0` there.

Existence: intermediate value theorem with the endpoint values of the paper.
Uniqueness: for `θ ∈ (0, π/T)` and `c = cos θ`, `s_t(c) sin θ = sin(tθ)`, so a root means
`s_{T+1}(c)/s_T(c) = ±b`, and this ratio is strictly increasing in `c > cos(π/T)`
(`chebS_ratio_strictMono`); `cos` is injective on `[0, π]`.
(The paper argues uniqueness through optimality of the bound; this is a direct proof.)
-/
import EMA.Auxiliary.Chebyshev

namespace EMA

open Real Set

noncomputable section

section Intervals

variable {T : ℕ}

lemma natCast_pos_of_one_le (hT : 1 ≤ T) : (0 : ℝ) < T := by exact_mod_cast hT

lemma root_lo_lt_mid (hT : 1 ≤ T) : π / (2 * T + 1) < π / (T + 1) := by
  have := natCast_pos_of_one_le hT
  apply div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)

lemma root_mid_lt_hi (_hT : 1 ≤ T) : π / (T + 1) < 2 * π / (2 * T + 1) := by
  have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pi_pos]

lemma root_hi_lt_pi_div (hT : 1 ≤ T) : 2 * π / (2 * T + 1) < π / T := by
  have := natCast_pos_of_one_le hT
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pi_pos]

lemma root_lo_pos : 0 < π / (2 * (T : ℝ) + 1) := by positivity

end Intervals

/-- Existence of `θ_T`. -/
theorem spectral_root_exists {b : ℝ} (_hb0 : 0 < b) (hb1 : b < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∃ θ ∈ Ioo (π / (2 * T + 1)) (π / (T + 1)), sin ((T + 1) * θ) - b * sin (T * θ) = 0 := by
  have hTpos := natCast_pos_of_one_le hT
  set f := fun θ : ℝ => sin ((T + 1) * θ) - b * sin (T * θ)
  have hf : ContinuousOn f (Icc (π / (2 * T + 1)) (π / (T + 1))) := by
    apply Continuous.continuousOn; fun_prop
  have hlo : 0 < f (π / (2 * T + 1)) := by
    simp only [f]
    have h1 : (T + 1) * (π / (2 * T + 1)) = π - T * (π / (2 * T + 1)) := by
      field_simp; ring
    rw [h1, sin_pi_sub]
    have : 0 < sin (T * (π / (2 * T + 1))) := by
      apply sin_pos_of_pos_of_lt_pi (by positivity)
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
    nlinarith
  have hhi : f (π / (T + 1)) < 0 := by
    simp only [f]
    have h1 : (T + 1) * (π / (T + 1)) = π := by field_simp
    rw [h1, sin_pi, zero_sub, neg_lt_zero]
    apply mul_pos ‹_›
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Ioo' (root_lo_lt_mid hT).le hf ⟨hhi, hlo⟩
  exact ⟨θ, hθ, hθ0⟩

/-- Existence of `θ'_T`. -/
theorem spectral_root'_exists {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∃ θ ∈ Ioo (π / (T + 1)) (2 * π / (2 * T + 1)), sin ((T + 1) * θ) + b * sin (T * θ) = 0 := by
  have hTpos := natCast_pos_of_one_le hT
  set f := fun θ : ℝ => sin ((T + 1) * θ) + b * sin (T * θ)
  have hf : ContinuousOn f (Icc (π / (T + 1)) (2 * π / (2 * T + 1))) := by
    apply Continuous.continuousOn; fun_prop
  have hlo : 0 < f (π / (T + 1)) := by
    simp only [f]
    have h1 : (T + 1) * (π / (T + 1)) = π := by field_simp
    rw [h1, sin_pi, zero_add]
    apply mul_pos hb0
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hhi : f (2 * π / (2 * T + 1)) < 0 := by
    simp only [f]
    have h1 : (T + 1) * (2 * π / (2 * T + 1)) = π / (2 * T + 1) + π := by field_simp; ring
    have h2 : T * (2 * π / (2 * T + 1)) = π - π / (2 * T + 1) := by field_simp; ring
    rw [h1, h2, sin_add_pi, sin_pi_sub]
    have : 0 < sin (π / (2 * T + 1)) := by
      apply sin_pos_of_pos_of_lt_pi root_lo_pos
      rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
    nlinarith
  obtain ⟨θ, hθ, hθ0⟩ :=
    intermediate_value_Ioo' ((root_mid_lt_hi hT).le) hf ⟨hhi, hlo⟩
  exact ⟨θ, hθ, hθ0⟩

/-- For `θ ∈ (0, π/T)`: `cos(π/T) < cos θ`. -/
lemma cos_pi_div_lt_cos {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / T) :
    cos (π / T) < cos θ :=
  cos_lt_cos_of_nonneg_of_le_pi h0.le (pi_div_le_pi hT) h1

/-- A root of `sin((T+1)θ) = σ b sin(Tθ)` in `(0, π/T)` gives `s_{T+1}(cos θ)/s_T(cos θ) = σ b`. -/
lemma ratio_of_root {T : ℕ} (hT : 1 ≤ T) {θ σb : ℝ} (h0 : 0 < θ) (h1 : θ < π / T)
    (hroot : sin ((T + 1) * θ) = σb * sin (T * θ)) :
    chebS (cos θ) (T + 1) / chebS (cos θ) T = σb := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (h1.trans_le (pi_div_le_pi hT))
  have hpos := chebS_pos hT (cos_pi_div_lt_cos hT h0 h1) hT le_rfl
  have e1 := chebS_cos_mul_sin θ (T + 1)
  have e2 := chebS_cos_mul_sin θ T
  push_cast at e1
  rw [← e1, ← e2] at hroot
  rw [div_eq_iff hpos.ne']
  have : (chebS (cos θ) (T + 1) - σb * chebS (cos θ) T) * sin θ = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_right hsin.ne'
  linarith

/-- Uniqueness of a root of `sin((T+1)θ) = σ b sin(Tθ)` in `(0, π/T)`, for any real `σb`. -/
theorem spectral_root_unique {T : ℕ} (hT : 1 ≤ T) (σb : ℝ) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo 0 (π / T)) (h₂ : θ₂ ∈ Ioo 0 (π / T))
    (r₁ : sin ((T + 1) * θ₁) = σb * sin (T * θ₁)) (r₂ : sin ((T + 1) * θ₂) = σb * sin (T * θ₂)) :
    θ₁ = θ₂ := by
  have q₁ := ratio_of_root hT h₁.1 h₁.2 r₁
  have q₂ := ratio_of_root hT h₂.1 h₂.2 r₂
  have c₁ := cos_pi_div_lt_cos hT h₁.1 h₁.2
  have c₂ := cos_pi_div_lt_cos hT h₂.1 h₂.2
  have hc : cos θ₁ = cos θ₂ := by
    rcases lt_trichotomy (cos θ₁) (cos θ₂) with h | h | h
    · have := chebS_ratio_strictMono hT c₁ h hT le_rfl; linarith
    · exact h
    · have := chebS_ratio_strictMono hT c₂ h hT le_rfl; linarith
  have hpi := pi_div_le_pi hT
  exact injOn_cos ⟨h₁.1.le, h₁.2.le.trans hpi⟩ ⟨h₂.1.le, h₂.2.le.trans hpi⟩ hc

/-- `∃!` form for `θ_T`. -/
theorem spectral_root_existsUnique {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∃! θ, θ ∈ Ioo (π / (2 * T + 1)) (π / (T + 1)) ∧
      sin ((T + 1) * θ) - b * sin (T * θ) = 0 := by
  obtain ⟨θ, hθ, h0⟩ := spectral_root_exists hb0 hb1 hT
  refine ⟨θ, ⟨hθ, h0⟩, fun θ' ⟨hθ', h0'⟩ => ?_⟩
  have sub : ∀ x ∈ Ioo (π / (2 * T + 1)) (π / (T + 1)), x ∈ Ioo 0 (π / T) := fun x hx =>
    ⟨root_lo_pos.trans hx.1,
      hx.2.trans ((root_mid_lt_hi hT).trans (root_hi_lt_pi_div hT))⟩
  exact spectral_root_unique hT b (sub θ' hθ') (sub θ hθ) (by linarith) (by linarith)

/-- `∃!` form for `θ'_T`. -/
theorem spectral_root'_existsUnique {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∃! θ, θ ∈ Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) ∧
      sin ((T + 1) * θ) + b * sin (T * θ) = 0 := by
  obtain ⟨θ, hθ, h0⟩ := spectral_root'_exists hb0 hb1 hT
  refine ⟨θ, ⟨hθ, h0⟩, fun θ' ⟨hθ', h0'⟩ => ?_⟩
  have sub : ∀ x ∈ Ioo (π / (T + 1)) (2 * π / (2 * T + 1)), x ∈ Ioo 0 (π / T) := fun x hx =>
    ⟨(root_lo_pos.trans (root_lo_lt_mid hT)).trans hx.1, hx.2.trans (root_hi_lt_pi_div hT)⟩
  exact spectral_root_unique hT (-b) (sub θ' hθ') (sub θ hθ) (by linarith) (by linarith)

end

end EMA
