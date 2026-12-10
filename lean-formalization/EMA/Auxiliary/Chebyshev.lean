/-
The sequence `s_0 = 0`, `s_1 = 1`, `s_{t+1} = 2c s_t - s_{t-1}` of `lem:directional_energy`
(Chebyshev polynomials of the second kind, `s_t = U_{t-1}(c)`).

* `chebS_cos_mul_sin` : `s_t(cos θ) sin θ = sin(tθ)`.
* `chebS_neg`         : `s_t(-c) = (-1)^{t-1} s_t(c)` (written `(-1)^(t+1)`).
* `chebS_ge_of_one_le`: `c ≥ 1 ⇒ s_t ≥ t`.
* `chebS_pos`         : `T ≥ 1`, `c > cos(π/T)`, `1 ≤ t ≤ T ⇒ s_t > 0`.
* `chebS_ratio_strictMono` : `c ↦ s_{t+1}(c)/s_t(c)` is strictly increasing on
  `(cos(π/T), ∞)` for `1 ≤ t ≤ T` (used for uniqueness of the spectral roots).
-/
import Mathlib

namespace EMA

open Real

noncomputable section

/-- `s_t(c)`: `s_0 = 0`, `s_1 = 1`, `s_{t+2} = 2c s_{t+1} - s_t`. -/
def chebS (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * chebS c (n + 1) - chebS c n

@[simp] lemma chebS_zero (c : ℝ) : chebS c 0 = 0 := rfl
@[simp] lemma chebS_one (c : ℝ) : chebS c 1 = 1 := rfl
lemma chebS_succ_succ (c : ℝ) (n : ℕ) :
    chebS c (n + 2) = 2 * c * chebS c (n + 1) - chebS c n := rfl

lemma chebS_two (c : ℝ) : chebS c 2 = 2 * c := by simp [chebS_succ_succ]

/-- `s_t(cos θ) sin θ = sin(tθ)`. -/
theorem chebS_cos_mul_sin (θ : ℝ) (n : ℕ) : chebS (cos θ) n * sin θ = sin (n * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [chebS_succ_succ, sub_mul, mul_assoc, ih (n + 1) (by omega), ih n (by omega)]
      have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, sin_add, sin_sub]
      ring

/-- `s_t(-c) = (-1)^{t+1} s_t(c)`. -/
theorem chebS_neg (c : ℝ) (n : ℕ) : chebS (-c) n = (-1) ^ (n + 1) * chebS c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [chebS_succ_succ, chebS_succ_succ, ih (n + 1) (by omega), ih n (by omega)]
      ring

/-- For `c ≥ 1`: `s_{t+1} - s_t ≥ 1` and `s_t ≥ t`. -/
theorem chebS_ge_of_one_le {c : ℝ} (hc : 1 ≤ c) (n : ℕ) :
    1 ≤ chebS c (n + 1) - chebS c n ∧ (n : ℝ) ≤ chebS c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ chebS c (n + 1) := by push_cast; linarith
    refine ⟨?_, h3⟩
    rw [chebS_succ_succ]
    have : 0 ≤ chebS c (n + 1) := le_trans (by positivity) h3
    nlinarith

lemma pi_div_pos {T : ℕ} (hT : 1 ≤ T) : 0 < π / T := by
  have : (0 : ℝ) < T := by exact_mod_cast hT
  positivity

lemma pi_div_le_pi {T : ℕ} (hT : 1 ≤ T) : π / T ≤ π := by
  have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact div_le_self pi_pos.le this

/-- For `T ≥ 1`, `c > cos(π/T)` and `1 ≤ t ≤ T`: `s_t(c) > 0`. -/
theorem chebS_pos {T : ℕ} (hT : 1 ≤ T) {c : ℝ} (hc : cos (π / T) < c) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) : 0 < chebS c t := by
  rcases le_or_gt 1 c with h1 | h1
  · have := (chebS_ge_of_one_le h1 t).2
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    linarith
  · -- `c = cos θ` with `0 < θ < π/T`
    have hm1 : -1 ≤ cos (π / T) := neg_one_le_cos _
    set θ := arccos c with hθ
    have hcθ : cos θ = c := cos_arccos (by linarith) h1.le
    have hθpos : 0 < θ := arccos_pos.mpr h1
    have hθlt : θ < π / T := by
      have := arccos_lt_arccos hm1 hc h1.le
      rwa [arccos_cos (pi_div_pos hT).le (pi_div_le_pi hT)] at this
    have hsinθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos (lt_of_lt_of_le hθlt (pi_div_le_pi hT))
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have htθ : (t : ℝ) * θ < π := by
      have : (t : ℝ) ≤ T := by exact_mod_cast htT
      calc (t : ℝ) * θ ≤ T * θ := by gcongr
        _ < T * (π / T) := by gcongr
        _ = π := by field_simp
    have htpos : 0 < (t : ℝ) * θ := by
      have : (0 : ℝ) < t := by exact_mod_cast ht1
      positivity
    have key := chebS_cos_mul_sin θ t
    rw [hcθ] at key
    have : 0 < chebS c t * sin θ := by rw [key]; exact sin_pos_of_pos_of_lt_pi htpos htθ
    exact pos_of_mul_pos_left this hsinθ.le

/-- For `c ≠ 0` region of positivity: the ratio `r_t(c) = s_{t+1}(c)/s_t(c)` is strictly increasing
in `c` on `(cos(π/T), ∞)` for `1 ≤ t ≤ T`. -/
theorem chebS_ratio_strictMono {T : ℕ} (hT : 1 ≤ T) {c₁ c₂ : ℝ} (h₁ : cos (π / T) < c₁)
    (h₁₂ : c₁ < c₂) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    chebS c₁ (t + 1) / chebS c₁ t < chebS c₂ (t + 1) / chebS c₂ t := by
  have h₂ : cos (π / T) < c₂ := h₁.trans h₁₂
  induction t, ht1 using Nat.le_induction with
  | base => simp [chebS_two]; linarith
  | succ t ht ih =>
    have ih := ih (by omega)
    have p1 := chebS_pos hT h₁ ht (by omega)
    have p1' := chebS_pos hT h₁ (by omega : 1 ≤ t + 1) htT
    have p2 := chebS_pos hT h₂ ht (by omega)
    have p2' := chebS_pos hT h₂ (by omega : 1 ≤ t + 1) htT
    have e1 : chebS c₁ (t + 1 + 1) / chebS c₁ (t + 1)
        = 2 * c₁ - 1 / (chebS c₁ (t + 1) / chebS c₁ t) := by
      rw [chebS_succ_succ]; field_simp
    have e2 : chebS c₂ (t + 1 + 1) / chebS c₂ (t + 1)
        = 2 * c₂ - 1 / (chebS c₂ (t + 1) / chebS c₂ t) := by
      rw [chebS_succ_succ]; field_simp
    rw [e1, e2]
    have hr1 : 0 < chebS c₁ (t + 1) / chebS c₁ t := div_pos p1' p1
    have : 1 / (chebS c₂ (t + 1) / chebS c₂ t) < 1 / (chebS c₁ (t + 1) / chebS c₁ t) :=
      one_div_lt_one_div_of_lt hr1 ih
    linarith

end

end EMA
