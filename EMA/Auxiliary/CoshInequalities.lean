/-
Pointwise inequalities for `x ↦ cosh (λ ‖x‖)` in a real inner product space.

These are the two deterministic ingredients of the Hilbert-space (Pinelis-type) maximal
concentration bound `eq:martingale_maximal_concentration` (`lem:martingale_moments`):

* `cosh_sqrt_convex` : `v ↦ cosh √v` is convex on `[0, ∞)` (power series with nonnegative
  coefficients `v ↦ ∑ vⁿ/(2n)!`).
* `cosh_norm_add_le` : for `‖d‖ ≤ c`,
  `cosh (λ‖x + d‖) ≤ cosh (λ‖x‖) cosh (λc) + ⟪pinVec λ c x, d⟫`
  with `pinVec λ c x = (sinh (λ‖x‖) sinh (λc) / (c ‖x‖)) • x`.
* `cosh_norm_ge_tangent` : `cosh (λ‖y‖) ≥ cosh (λ‖x‖) + ⟪coshGrad λ x, y - x⟫`
  with `coshGrad λ x = (λ sinh (λ‖x‖) / ‖x‖) • x` (subgradient inequality).
-/
import Mathlib

namespace EMA

open Real
open scoped InnerProductSpace RealInnerProductSpace Nat

noncomputable section

/-- Tangent-line inequality for `cosh`: `cosh u ≥ cosh v + sinh v (u - v)`. -/
lemma cosh_ge_tangent (u v : ℝ) : cosh v + sinh v * (u - v) ≤ cosh u := by
  have h1 := Real.add_one_le_exp (u - v)
  have h2 := Real.add_one_le_exp (-(u - v))
  have e1 : exp u = exp v * exp (u - v) := by rw [← Real.exp_add]; ring_nf
  have e2 : exp (-u) = exp (-v) * exp (-(u - v)) := by rw [← Real.exp_add]; ring_nf
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, e1, e2]
  have hv := Real.exp_pos v
  have hv' := Real.exp_pos (-v)
  nlinarith [mul_le_mul_of_nonneg_left h1 hv.le, mul_le_mul_of_nonneg_left h2 hv'.le]

/-- `cosh √v = ∑ vⁿ / (2n)!` for `v ≥ 0`. -/
lemma hasSum_cosh_sqrt {v : ℝ} (hv : 0 ≤ v) :
    HasSum (fun n : ℕ => v ^ n / ((2 * n)! : ℝ)) (cosh (√v)) := by
  have h := Real.hasSum_cosh (√v)
  convert h using 2 with n
  rw [pow_mul, Real.sq_sqrt hv]

/-- `v ↦ cosh √v` is convex on `[0, ∞)` (two-point form). -/
lemma cosh_sqrt_convex {v₁ v₂ θ : ℝ} (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    cosh (√(θ * v₁ + (1 - θ) * v₂)) ≤ θ * cosh (√v₁) + (1 - θ) * cosh (√v₂) := by
  have hv : 0 ≤ θ * v₁ + (1 - θ) * v₂ := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have hs := hasSum_cosh_sqrt hv
  have hs' := ((hasSum_cosh_sqrt h₁).mul_left θ).add ((hasSum_cosh_sqrt h₂).mul_left (1 - θ))
  refine hasSum_le (fun n => ?_) hs hs'
  have hc := (convexOn_pow n).2 (Set.mem_Ici.2 h₁) (Set.mem_Ici.2 h₂) hθ₀
    (by linarith : (0 : ℝ) ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at hc
  have hf : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right hc hf.le

/-- The linear correction vector in the Pinelis upper bound. -/
def pinVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (lam c : ℝ) (x : E) : E :=
  (sinh (lam * ‖x‖) * sinh (lam * c) / (c * ‖x‖)) • x

/-- The gradient of `x ↦ cosh (λ‖x‖)` (with value `0` at `x = 0`). -/
def coshGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (lam : ℝ) (x : E) : E :=
  (lam * sinh (lam * ‖x‖) / ‖x‖) • x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar core of the Pinelis bound: for `|S| ≤ C`, `C > 0`, `A ≥ 0`,
`cosh √(A² + 2AS + C²) ≤ cosh A cosh C + (S/C) sinh A sinh C`. -/
lemma cosh_sqrt_chord {A C S : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hS : |S| ≤ C) :
    cosh (√(A ^ 2 + 2 * A * S + C ^ 2)) ≤ cosh A * cosh C + S / C * (sinh A * sinh C) := by
  have hS1 := neg_abs_le S
  have hS2 := le_abs_self S
  set θ := (C - S) / (2 * C) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hlin : A ^ 2 + 2 * A * S + C ^ 2 = θ * (A - C) ^ 2 + (1 - θ) * (A + C) ^ 2 := by
    rw [hθ]; field_simp; ring
  have key := cosh_sqrt_convex (sq_nonneg (A - C)) (sq_nonneg (A + C)) hθ0 hθ1
  rw [← hlin, Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith), Real.cosh_abs] at key
  refine key.trans (le_of_eq ?_)
  rw [Real.cosh_sub, Real.cosh_add, hθ]
  field_simp
  ring

/-- Pinelis-type pointwise upper bound. -/
theorem cosh_norm_add_le {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (x d : E) (hd : ‖d‖ ≤ c) :
    cosh (lam * ‖x + d‖) ≤ cosh (lam * ‖x‖) * cosh (lam * c) + ⟪pinVec lam c x, d⟫ := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · -- `c = 0`: `d = 0`
    subst hc0
    have : d = 0 := norm_le_zero_iff.1 hd
    simp [this]
  rcases hlam.eq_or_lt with hl0 | hlpos
  · subst hl0; simp [pinVec]
  set a := ‖x‖ with ha
  -- the projection `s` of `d` on the direction of `x`
  set s : ℝ := if a = 0 then 0 else ⟪x, d⟫ / a with hs
  have hxd : ⟪x, d⟫ = a * s := by
    by_cases h0 : a = 0
    · have : x = 0 := norm_eq_zero.1 h0
      simp [hs, h0, this]
    · simp only [hs, h0, ↓reduceIte]; field_simp
  have hsabs : |s| ≤ c := by
    by_cases h0 : a = 0
    · simp [hs, h0]; exact hcpos.le
    · simp only [hs, h0, ↓reduceIte]
      rw [abs_div, abs_of_nonneg (norm_nonneg x)]
      rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0))]
      calc |⟪x, d⟫| ≤ ‖x‖ * ‖d‖ := abs_real_inner_le_norm x d
        _ ≤ c * a := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg x)
  have hinner : ⟪pinVec lam c x, d⟫ = (lam * s) / (lam * c) * (sinh (lam * a) * sinh (lam * c)) := by
    by_cases h0 : a = 0
    · have : x = 0 := norm_eq_zero.1 h0
      simp [pinVec, this, hs, h0]
    · rw [pinVec, real_inner_smul_left, hxd, ← ha]
      field_simp
  -- norm bound
  have hnorm : ‖x + d‖ ^ 2 ≤ a ^ 2 + 2 * a * s + c ^ 2 := by
    rw [norm_add_sq_real, hxd]
    nlinarith [norm_nonneg d]
  have hA : 0 ≤ lam * a := mul_nonneg hlam (norm_nonneg x)
  have hC : 0 < lam * c := mul_pos hlpos hcpos
  have hS : |lam * s| ≤ lam * c := by
    rw [abs_mul, abs_of_pos hlpos]; exact mul_le_mul_of_nonneg_left hsabs hlam
  have hchord := cosh_sqrt_chord hA hC hS
  have hmono : cosh (lam * ‖x + d‖) ≤
      cosh (√((lam * a) ^ 2 + 2 * (lam * a) * (lam * s) + (lam * c) ^ 2)) := by
    rw [Real.cosh_le_cosh]
    rw [abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show lam * ‖x + d‖ = √((lam * ‖x + d‖) ^ 2) from
      (Real.sqrt_sq (mul_nonneg hlam (norm_nonneg _))).symm]
    apply Real.sqrt_le_sqrt
    have : (lam * ‖x + d‖) ^ 2 = lam ^ 2 * ‖x + d‖ ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hnorm (sq_nonneg lam)
    nlinarith [this]
  rw [hinner]
  linarith

/-- Subgradient (tangent) inequality for `x ↦ cosh (λ‖x‖)`. -/
theorem cosh_norm_ge_tangent (lam : ℝ) (x y : E) :
    cosh (lam * ‖x‖) + ⟪coshGrad lam x, y - x⟫ ≤ cosh (lam * ‖y‖) := by
  by_cases h0 : x = 0
  · subst h0
    simp [coshGrad, Real.one_le_cosh]
  have ha : 0 < ‖x‖ := norm_pos_iff.2 h0
  set t := ⟪x, y⟫ / ‖x‖ with ht
  have htle : |t| ≤ ‖y‖ := by
    rw [ht, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ = ‖y‖ * ‖x‖ := mul_comm _ _
  have hinner : ⟪coshGrad lam x, y - x⟫ = sinh (lam * ‖x‖) * (lam * t - lam * ‖x‖) := by
    rw [coshGrad, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, ht]
    field_simp
  have h1 := cosh_ge_tangent (lam * t) (lam * ‖x‖)
  have h2 : cosh (lam * t) ≤ cosh (lam * ‖y‖) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y)]
    exact mul_le_mul_of_nonneg_left htle (abs_nonneg _)
  rw [hinner]
  linarith

end

end EMA
