/-
Magnitude and sensitivity bounds for SGD, Momentum, Adam and signSGD
(appendix A, `prop:optimizer_updates`). The Muon row is in `EMA/Foundations/Polar.lean`.

Conventions (paper → Lean):
* Gradients for coordinatewise optimizers are `g : ℕ → ι → ℝ` (`ι` finite, `d = card ι`). The
  Euclidean norm is `l2norm x = ‖WithLp.toLp 2 x‖` in Mathlib's `EuclideanSpace ℝ ι`, and the
  ∞-norm bound `‖u‖_∞ ≤ c` is stated coordinatewise as `∀ j, |u_j| ≤ c`.
* `m_{-1} = v_{-1} = 0` is built into `momentum` and `secondMoment` (index shift, see
  `EMA/Foundations/Optimizers.lean`). Bias correction divides by `1 - β^{t+1}`.
* `a_{t,s} = momentWeight β₁ t s` and `b_{t,s} = momentWeight β₂ t s` (`0^0 = 1` is Lean's
  `pow`). The sum `∑_s a_{t,s}²/b_{t,s}` with `0/0 = 0` and `a²/0 = +∞` is
  `adamRatioSum β₁ β₂ t : ℝ≥0∞` (ENNReal division has exactly these conventions).
* `min{G/ε, √S}` with `√(+∞) = +∞` is `adamConst`; `min{G/ε, √(d S)}` is `adamNormConst`.
  `ofReal_adamConst` and `ofReal_adamNormConst` check these against the ENNReal expressions.
* Sensitivity (`ass:update_sensitivity`) for an optimizer with state from `g_0, …, g_{t-1}`:
  two gradient histories `g, g'` with `g_s = g'_s` for `s < t` (shared preceding state); the
  bound must hold for all current gradients of norm `≤ G` (this contains every conditional
  support allowed by `ass:bounded_stochastic_gradients`).
* "κ_t = +∞" is formalized as: for every real `κ` there are admissible gradients violating the
  `κ`-Lipschitz bound (`sign_not_lipschitz`).
-/
import EMA.Foundations.Optimizers

namespace EMA

open Finset

noncomputable section

/-! ### Euclidean norm on coordinate vectors -/

section L2

variable {ι : Type*} [Fintype ι]

/-- Euclidean norm of `x : ι → ℝ` (Mathlib's norm on `EuclideanSpace ℝ ι`). -/
def l2norm (x : ι → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖

lemma l2norm_eq (x : ι → ℝ) : l2norm x = √(∑ j, x j ^ 2) := by
  rw [l2norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma l2norm_nonneg (x : ι → ℝ) : 0 ≤ l2norm x := norm_nonneg _

lemma l2norm_sq (x : ι → ℝ) : l2norm x ^ 2 = ∑ j, x j ^ 2 := by
  rw [l2norm_eq, Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)]

lemma abs_le_l2norm (x : ι → ℝ) (j : ι) : |x j| ≤ l2norm x := by
  rw [l2norm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ j))

/-- Coordinatewise domination `|x_j| ≤ c |y_j|` (`c ≥ 0`) gives `‖x‖ ≤ c ‖y‖`. -/
lemma l2norm_le_of_abs_le {x y : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, |x j| ≤ c * |y j|) :
    l2norm x ≤ c * l2norm y := by
  rw [l2norm_eq, l2norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), mul_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun j _ => ?_)
  rw [← sq_abs (x j), ← sq_abs (y j), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2

/-- `|x_j| ≤ c` for all `j` gives `‖x‖² ≤ card ι · c²`. -/
lemma l2norm_sq_le_of_forall_abs_le {x : ι → ℝ} {c : ℝ} (h : ∀ j, |x j| ≤ c) :
    l2norm x ^ 2 ≤ Fintype.card ι * c ^ 2 := by
  rw [l2norm_sq]
  calc ∑ j, x j ^ 2 ≤ ∑ _j : ι, c ^ 2 := sum_le_sum fun j _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = _ := by simp

lemma l2norm_sum_smul_le {S : Type*} (s : Finset S) (a : S → ℝ) (x : S → ι → ℝ) :
    l2norm (∑ k ∈ s, a k • x k) ≤ ∑ k ∈ s, |a k| * l2norm (x k) := by
  unfold l2norm
  rw [WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma l2norm_single [DecidableEq ι] (j : ι) (c : ℝ) :
    l2norm (fun i => if i = j then c else 0) = |c| := by
  rw [l2norm_eq, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp [ite_pow]

end L2

/-! ### Geometric weights and moment expansions -/

/-- `∑_{s=0}^t (1-β) β^{t-s} = 1 - β^{t+1}`. -/
lemma geom_weight_sum (β : ℝ) (t : ℕ) :
    ∑ s ∈ range (t + 1), (1 - β) * β ^ (t - s) = 1 - β ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have : ∑ s ∈ range (t + 1), (1 - β) * β ^ (t + 1 - s)
        = β * ∑ s ∈ range (t + 1), (1 - β) * β ^ (t - s) := by
      rw [mul_sum]; refine sum_congr rfl fun s hs => ?_
      rw [show t + 1 - s = (t - s) + 1 by have := mem_range.mp hs; omega, pow_succ]; ring
    rw [this, ih]; ring

lemma one_sub_pow_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) : 0 < 1 - β ^ (t + 1) := by
  have := pow_lt_one₀ hβ0 hβ1 (n := t + 1) (by omega); linarith

lemma momentWeight_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t s : ℕ) :
    0 ≤ momentWeight β t s :=
  div_nonneg (mul_nonneg (by linarith) (pow_nonneg hβ0 _)) (one_sub_pow_pos hβ0 hβ1 t).le

/-- `∑_{s=0}^t a_{t,s} = 1` (and likewise for `b_{t,s}`), `β ∈ [0,1)`. -/
theorem momentWeight_sum {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    ∑ s ∈ range (t + 1), momentWeight β t s = 1 := by
  unfold momentWeight
  rw [← sum_div, geom_weight_sum, div_self (one_sub_pow_pos hβ0 hβ1 t).ne']

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma momentum_succ (β₁ : ℝ) (g : ℕ → E) (t : ℕ) :
    momentum β₁ g (t + 1) = β₁ • momentum β₁ g t + (1 - β₁) • g (t + 1) := rfl

/-- `eq:momentum_update_expansion`: `m_t = (1-β₁) ∑_{s=0}^t β₁^{t-s} g_s`. -/
theorem momentum_eq (β₁ : ℝ) (g : ℕ → E) (t : ℕ) :
    momentum β₁ g t = ∑ s ∈ range (t + 1), ((1 - β₁) * β₁ ^ (t - s)) • g s := by
  induction t with
  | zero => simp [momentum]
  | succ t ih =>
    rw [momentum_succ, ih, sum_range_succ (n := t + 1), smul_sum, Nat.sub_self, pow_zero,
      mul_one]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [smul_smul, show t + 1 - s = (t - s) + 1 by have := mem_range.mp hs; omega, pow_succ]
    congr 1; ring

/-- Bias-corrected first moment `m̂_t = m_t / (1 - β₁^{t+1})`. -/
def mhat (β₁ : ℝ) (g : ℕ → E) (t : ℕ) : E := (1 - β₁ ^ (t + 1))⁻¹ • momentum β₁ g t

/-- `eq:optimizer_normalized_moments` (first part): `m̂_t = ∑_{s=0}^t a_{t,s} g_s`. -/
theorem mhat_eq (β₁ : ℝ) (g : ℕ → E) (t : ℕ) :
    mhat β₁ g t = ∑ s ∈ range (t + 1), momentWeight β₁ t s • g s := by
  rw [mhat, momentum_eq, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_smul, momentWeight]; congr 1; ring

/-- `eq:optimizer_first_moment_difference` (first part): with a shared preceding state,
`m_t - m'_t = (1-β₁)(g_t - g'_t)`. -/
theorem momentum_sub_of_eq (β₁ : ℝ) (g g' : ℕ → E) (t : ℕ) (h : ∀ s < t, g s = g' s) :
    momentum β₁ g t - momentum β₁ g' t = (1 - β₁) • (g t - g' t) := by
  rw [momentum_eq, momentum_eq, ← sum_sub_distrib, sum_range_succ, Nat.sub_self, pow_zero,
    mul_one, ← smul_sub]
  have : ∑ s ∈ range t, (((1 - β₁) * β₁ ^ (t - s)) • g s - ((1 - β₁) * β₁ ^ (t - s)) • g' s)
      = 0 := sum_eq_zero fun s hs => by rw [h s (mem_range.mp hs), sub_self]
  rw [this, zero_add]

/-- `eq:optimizer_first_moment_difference` (second part): `m̂_t - m̂'_t = a_{t,t}(g_t - g'_t)`. -/
theorem mhat_sub_of_eq (β₁ : ℝ) (g g' : ℕ → E) (t : ℕ) (h : ∀ s < t, g s = g' s) :
    mhat β₁ g t - mhat β₁ g' t = momentWeight β₁ t t • (g t - g' t) := by
  rw [mhat, mhat, ← smul_sub, momentum_sub_of_eq β₁ g g' t h, smul_smul, momentWeight,
    Nat.sub_self, pow_zero, mul_one, div_eq_inv_mul]

end Module

section Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `eq:optimizer_first_moment_bound`: `‖m_t‖ ≤ G(1 - β₁^{t+1})` for `β₁ ∈ [0,1]`. -/
theorem momentum_norm_le {β₁ G : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ ≤ 1) (g : ℕ → E) (t : ℕ)
    (hg : ∀ s ≤ t, ‖g s‖ ≤ G) : ‖momentum β₁ g t‖ ≤ G * (1 - β₁ ^ (t + 1)) := by
  rw [momentum_eq, ← geom_weight_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  have hc : 0 ≤ (1 - β₁) * β₁ ^ (t - s) := mul_nonneg (by linarith) (pow_nonneg hβ0 _)
  rw [norm_smul, Real.norm_of_nonneg hc, mul_comm G]
  exact mul_le_mul_of_nonneg_left (hg s (Nat.lt_succ_iff.mp (mem_range.mp hs))) hc

/-- `‖m̂_t‖ ≤ G` for `β₁ ∈ [0,1)`. -/
theorem mhat_norm_le {β₁ G : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (g : ℕ → E) (t : ℕ)
    (hg : ∀ s ≤ t, ‖g s‖ ≤ G) : ‖mhat β₁ g t‖ ≤ G := by
  rw [mhat_eq]
  calc ‖∑ s ∈ range (t + 1), momentWeight β₁ t s • g s‖
      ≤ ∑ s ∈ range (t + 1), momentWeight β₁ t s * G := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
        rw [norm_smul, Real.norm_of_nonneg (momentWeight_nonneg hβ0 hβ1 t s)]
        exact mul_le_mul_of_nonneg_left (hg s (Nat.lt_succ_iff.mp (mem_range.mp hs)))
          (momentWeight_nonneg hβ0 hβ1 t s)
    _ = G := by rw [← sum_mul, momentWeight_sum hβ0 hβ1, one_mul]

omit [NormedSpace ℝ E] in
/-- SGD row: `u_t = g_t`, `‖u_t‖ ≤ G`, and the update map `g ↦ g` is `1`-Lipschitz. -/
theorem sgd_row {G : ℝ} (g : ℕ → E) (hg : ∀ t, ‖g t‖ ≤ G) :
    (∀ t, ‖g t‖ ≤ G) ∧ ∀ x y : E, ‖x - y‖ ≤ 1 * ‖x - y‖ :=
  ⟨hg, fun x y => by rw [one_mul]⟩

/-- Momentum row: `‖m_t‖ ≤ G(1-β₁^{t+1})`, and with a shared preceding state
`‖m_t - m'_t‖ ≤ (1-β₁)‖g_t - g'_t‖` (for all current gradients). -/
theorem momentum_row {β₁ G : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (g : ℕ → E)
    (hg : ∀ t, ‖g t‖ ≤ G) (t : ℕ) :
    ‖momentum β₁ g t‖ ≤ G * (1 - β₁ ^ (t + 1)) ∧
    ∀ g' : ℕ → E, (∀ s < t, g s = g' s) →
      ‖momentum β₁ g t - momentum β₁ g' t‖ ≤ (1 - β₁) * ‖g t - g' t‖ := by
  refine ⟨momentum_norm_le hβ0 hβ1.le g t (fun s _ => hg s), fun g' h => ?_⟩
  rw [momentum_sub_of_eq β₁ g g' t h, norm_smul, Real.norm_of_nonneg (by linarith)]

end Normed

/-! ### Adam -/

section Adam

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- `eq:optimizer_normalized_moments` coordinatewise: `m̂_{t,j} = ∑_s a_{t,s} g_{s,j}`. -/
lemma adam_mhat_coord (β₁ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (j : ι) :
    momentum β₁ g t j / (1 - β₁ ^ (t + 1))
      = ∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j := by
  have h := congrFun (mhat_eq β₁ g t) j
  simp only [mhat, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [div_eq_inv_mul, h]

omit [Fintype ι] in
lemma secondMoment_eq (β₂ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (j : ι) :
    secondMoment β₂ g t j = ∑ s ∈ range (t + 1), (1 - β₂) * β₂ ^ (t - s) * g s j ^ 2 := by
  induction t with
  | zero => simp [secondMoment]
  | succ t ih =>
    show β₂ * secondMoment β₂ g t j + (1 - β₂) * g (t + 1) j ^ 2 = _
    rw [ih, sum_range_succ (n := t + 1), mul_sum, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [show t + 1 - s = (t - s) + 1 by have := mem_range.mp hs; omega, pow_succ]; ring

omit [Fintype ι] in
/-- `eq:optimizer_normalized_moments` (second part): `v̂_{t,j} = ∑_s b_{t,s} g_{s,j}²`. -/
lemma adam_vhat_coord (β₂ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (j : ι) :
    secondMoment β₂ g t j / (1 - β₂ ^ (t + 1))
      = ∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2 := by
  rw [secondMoment_eq, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [momentWeight]; ring

omit [Fintype ι] in
lemma adamUpdate_eq (β₁ β₂ ε : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (j : ι) :
    adamUpdate β₁ β₂ ε g t j
      = (∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j)
        / (√(∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2) + ε) := by
  rw [adamUpdate, adam_mhat_coord, adam_vhat_coord]

/-- `∑_{s=0}^t a_{t,s}²/b_{t,s}` with `0/0 = 0` and `a²/0 = +∞`. -/
def adamRatioSum (β₁ β₂ : ℝ) (t : ℕ) : ENNReal :=
  ∑ s ∈ range (t + 1),
    ENNReal.ofReal (momentWeight β₁ t s ^ 2) / ENNReal.ofReal (momentWeight β₂ t s)

/-- `min{G/ε, √(∑ a²/b)}` with `√(+∞) = +∞`. -/
def adamConst (β₁ β₂ G ε : ℝ) (t : ℕ) : ℝ :=
  if adamRatioSum β₁ β₂ t = ⊤ then G / ε else min (G / ε) √((adamRatioSum β₁ β₂ t).toReal)

/-- `min{G/ε, √(d ∑ a²/b)}` with `√(+∞) = +∞`. -/
def adamNormConst (β₁ β₂ G ε : ℝ) (d t : ℕ) : ℝ :=
  if adamRatioSum β₁ β₂ t = ⊤ then G / ε
  else min (G / ε) √(d * (adamRatioSum β₁ β₂ t).toReal)

/-- Adam sensitivity constant `(a_{t,t} + √b_{t,t} min{G/ε, √(∑ a²/b)})/ε`. -/
def adamKappa (β₁ β₂ G ε : ℝ) (t : ℕ) : ℝ :=
  (momentWeight β₁ t t + √(momentWeight β₂ t t) * adamConst β₁ β₂ G ε t) / ε

lemma ratio_term_ne_top_iff (a b : ℝ) (hb : 0 ≤ b) :
    ENNReal.ofReal (a ^ 2) / ENNReal.ofReal b ≠ ⊤ ↔ (b = 0 → a = 0) := by
  rw [Ne, ENNReal.div_eq_top]
  simp only [ENNReal.ofReal_ne_top, false_and, or_false, ne_eq, ENNReal.ofReal_eq_zero,
    not_and, not_le]
  constructor
  · intro h hb0
    by_contra ha
    have : 0 < b := h (lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha)))
    linarith
  · intro h ha
    by_contra hb'
    have : a = 0 := h (le_antisymm (not_lt.mp hb') hb)
    rw [this] at ha; simp at ha

theorem adamRatioSum_ne_top_iff {β₁ β₂ : ℝ} (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (t : ℕ) :
    adamRatioSum β₁ β₂ t ≠ ⊤ ↔
      ∀ s ∈ range (t + 1), momentWeight β₂ t s = 0 → momentWeight β₁ t s = 0 := by
  rw [adamRatioSum, Ne, ENNReal.sum_eq_top]
  push Not
  exact forall₂_congr fun s _ =>
    ratio_term_ne_top_iff _ _ (momentWeight_nonneg hβ0 hβ1 t s)

theorem adamRatioSum_toReal {β₁ β₂ : ℝ} (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) {t : ℕ}
    (h : adamRatioSum β₁ β₂ t ≠ ⊤) :
    (adamRatioSum β₁ β₂ t).toReal
      = ∑ s ∈ range (t + 1), momentWeight β₁ t s ^ 2 / momentWeight β₂ t s := by
  have h' := (adamRatioSum_ne_top_iff hβ0 hβ1 t).mp h
  rw [adamRatioSum, ENNReal.toReal_sum]
  · refine sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (momentWeight_nonneg hβ0 hβ1 t s)]
  · intro s hs
    exact (ratio_term_ne_top_iff _ _ (momentWeight_nonneg hβ0 hβ1 t s)).mpr (h' s hs)

/-- The real constant `adamConst` is `min{G/ε, √S}` in `ℝ≥0∞` with `√(+∞) = +∞`. -/
theorem ofReal_adamConst (β₁ β₂ G ε : ℝ) (t : ℕ) :
    ENNReal.ofReal (adamConst β₁ β₂ G ε t)
      = min (ENNReal.ofReal (G / ε)) (adamRatioSum β₁ β₂ t ^ (1 / 2 : ℝ)) := by
  unfold adamConst
  split_ifs with h
  · rw [h, ENNReal.top_rpow_of_pos (by norm_num), min_top_right]
  · rw [ENNReal.ofReal_min, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal h]

/-- The real constant `adamNormConst` is `min{G/ε, √(d S)}` in `ℝ≥0∞`. -/
theorem ofReal_adamNormConst (β₁ β₂ G ε : ℝ) (d t : ℕ) (hd : d ≠ 0) :
    ENNReal.ofReal (adamNormConst β₁ β₂ G ε d t)
      = min (ENNReal.ofReal (G / ε)) ((d * adamRatioSum β₁ β₂ t) ^ (1 / 2 : ℝ)) := by
  unfold adamNormConst
  split_ifs with h
  · rw [h, ENNReal.mul_top (by exact_mod_cast hd), ENNReal.top_rpow_of_pos (by norm_num),
      min_top_right]
  · rw [ENNReal.ofReal_min, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (by norm_num),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal h, ENNReal.ofReal_natCast]

/-- Weighted Cauchy–Schwarz with zero weights: if `b ≥ 0` and `b_k = 0 ⇒ a_k = 0`, then
`(∑ a_k x_k)² ≤ (∑ a_k²/b_k)(∑ b_k x_k²)` (with `a²/0 = 0` in the real sum). -/
lemma weighted_cauchy_schwarz {S : Type*} (s : Finset S) (a b x : S → ℝ)
    (hb : ∀ k ∈ s, 0 ≤ b k) (hab : ∀ k ∈ s, b k = 0 → a k = 0) :
    (∑ k ∈ s, a k * x k) ^ 2 ≤ (∑ k ∈ s, a k ^ 2 / b k) * ∑ k ∈ s, b k * x k ^ 2 := by
  have h1 : ∑ k ∈ s, a k * x k = ∑ k ∈ s, (a k / √(b k)) * (√(b k) * x k) :=
    sum_congr rfl fun k hk => by
      by_cases h0 : b k = 0
      · simp [hab k hk h0, h0]
      · have : 0 < √(b k) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hb k hk) (Ne.symm h0))
        field_simp
  have h2 : ∑ k ∈ s, a k ^ 2 / b k = ∑ k ∈ s, (a k / √(b k)) ^ 2 :=
    sum_congr rfl fun k hk => by rw [div_pow, Real.sq_sqrt (hb k hk)]
  have h3 : ∑ k ∈ s, b k * x k ^ 2 = ∑ k ∈ s, (√(b k) * x k) ^ 2 :=
    sum_congr rfl fun k hk => by rw [mul_pow, Real.sq_sqrt (hb k hk)]
  rw [h1, h2, h3]
  exact sum_mul_sq_le_sq_mul_sq s _ _

variable {β₁ β₂ ε G : ℝ}

/-- Coordinatewise bound `|m̂_{t,j}| ≤ G`. -/
lemma abs_mhat_coord_le (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (g : ℕ → ι → ℝ) (t : ℕ)
    (hg : ∀ s ≤ t, l2norm (g s) ≤ G) (j : ι) :
    |∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j| ≤ G := by
  calc |∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j|
      ≤ ∑ s ∈ range (t + 1), momentWeight β₁ t s * G := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
        rw [abs_mul, abs_of_nonneg (momentWeight_nonneg hβ0 hβ1 t s)]
        exact mul_le_mul_of_nonneg_left
          ((abs_le_l2norm _ j).trans (hg s (Nat.lt_succ_iff.mp (mem_range.mp hs))))
          (momentWeight_nonneg hβ0 hβ1 t s)
    _ = G := by rw [← sum_mul, momentWeight_sum hβ0 hβ1, one_mul]

omit [Fintype ι] in
lemma vhat_coord_nonneg (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (g : ℕ → ι → ℝ) (t : ℕ) (j : ι) :
    0 ≤ ∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2 :=
  sum_nonneg fun s _ => mul_nonneg (momentWeight_nonneg hβ0 hβ1 t s) (sq_nonneg _)

/-- `eq:optimizer_weight_constant`, coordinatewise: `|u_{t,j}| ≤ min{G/ε, √(∑ a²/b)}`. -/
theorem adam_coord_bound (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (g : ℕ → ι → ℝ) (t : ℕ) (hg : ∀ s ≤ t, l2norm (g s) ≤ G) (j : ι) :
    |adamUpdate β₁ β₂ ε g t j| ≤ adamConst β₁ β₂ G ε t := by
  rw [adamUpdate_eq]
  set m := ∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j
  set v := ∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2
  have hv : 0 ≤ v := vhat_coord_nonneg hβ₂0 hβ₂1 g t j
  have hden : 0 < √v + ε := by positivity
  have hm : |m| ≤ G := abs_mhat_coord_le hβ₁0 hβ₁1 g t hg j
  have part1 : |m / (√v + ε)| ≤ G / ε := by
    rw [abs_div, abs_of_pos hden]
    calc |m| / (√v + ε) ≤ |m| / ε :=
          div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith [Real.sqrt_nonneg v])
      _ ≤ G / ε := div_le_div_of_nonneg_right hm hε.le
  unfold adamConst
  split_ifs with hS
  · exact part1
  · refine le_min part1 ?_
    rw [adamRatioSum_toReal hβ₂0 hβ₂1 hS]
    set R := ∑ s ∈ range (t + 1), momentWeight β₁ t s ^ 2 / momentWeight β₂ t s
    have hcs : m ^ 2 ≤ R * v :=
      weighted_cauchy_schwarz _ _ _ _ (fun s _ => momentWeight_nonneg hβ₂0 hβ₂1 t s)
        ((adamRatioSum_ne_top_iff hβ₂0 hβ₂1 t).mp hS)
    have hm' : |m| ≤ √R * √v := by
      rw [← Real.sqrt_mul' _ hv, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [Real.sqrt_nonneg R]

/-- Adam magnitude bound `‖u_t‖ ≤ min{G/ε, √(d ∑ a²/b)}` (Euclidean norm, `d = card ι`). -/
theorem adam_norm_bound (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (g : ℕ → ι → ℝ) (t : ℕ) (hg : ∀ s ≤ t, l2norm (g s) ≤ G) :
    l2norm (adamUpdate β₁ β₂ ε g t) ≤ adamNormConst β₁ β₂ G ε (Fintype.card ι) t := by
  have hG : 0 ≤ G := (l2norm_nonneg _).trans (hg 0 (Nat.zero_le t))
  -- `‖u_t‖ ≤ ‖m̂_t‖/ε ≤ G/ε`
  have part1 : l2norm (adamUpdate β₁ β₂ ε g t) ≤ G / ε := by
    have hmv : l2norm (fun j => ∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j) ≤ G := by
      have : (fun j => ∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j)
          = ∑ s ∈ range (t + 1), momentWeight β₁ t s • g s := by
        funext j; simp [Finset.sum_apply]
      rw [this]
      refine (l2norm_sum_smul_le _ _ _).trans ?_
      calc ∑ s ∈ range (t + 1), |momentWeight β₁ t s| * l2norm (g s)
          ≤ ∑ s ∈ range (t + 1), momentWeight β₁ t s * G := by
            refine sum_le_sum fun s hs => ?_
            rw [abs_of_nonneg (momentWeight_nonneg hβ₁0 hβ₁1 t s)]
            exact mul_le_mul_of_nonneg_left (hg s (Nat.lt_succ_iff.mp (mem_range.mp hs)))
              (momentWeight_nonneg hβ₁0 hβ₁1 t s)
        _ = G := by rw [← sum_mul, momentWeight_sum hβ₁0 hβ₁1, one_mul]
    have hcoord : ∀ j, |adamUpdate β₁ β₂ ε g t j|
        ≤ ε⁻¹ * |∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j| := by
      intro j
      have hd : 0 < √(∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2) + ε := by
        have := Real.sqrt_nonneg (∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2)
        linarith
      rw [adamUpdate_eq, abs_div, abs_of_pos hd, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hε
        (by linarith [Real.sqrt_nonneg (∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2)])
    calc l2norm (adamUpdate β₁ β₂ ε g t)
        ≤ ε⁻¹ * l2norm (fun j => ∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j) :=
          l2norm_le_of_abs_le (inv_nonneg.mpr hε.le) hcoord
      _ ≤ ε⁻¹ * G := mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr hε.le)
      _ = G / ε := by rw [div_eq_inv_mul]
  unfold adamNormConst
  split_ifs with hS
  · exact part1
  · refine le_min part1 ?_
    have hc : ∀ j, |adamUpdate β₁ β₂ ε g t j| ≤ √((adamRatioSum β₁ β₂ t).toReal) := by
      intro j
      have := adam_coord_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t hg j
      unfold adamConst at this
      simp only [hS, ↓reduceIte] at this
      exact this.trans (min_le_right _ _)
    have hsq := l2norm_sq_le_of_forall_abs_le hc
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
    exact Real.le_sqrt_of_sq_le hsq

/-- `|√(A + X²) - √(A + Y²)| ≤ |X - Y|` for `A ≥ 0`. -/
lemma abs_sqrt_add_sq_sub_le {A : ℝ} (hA : 0 ≤ A) (X Y : ℝ) :
    |√(A + X ^ 2) - √(A + Y ^ 2)| ≤ |X - Y| := by
  have key : ∀ X Y : ℝ, √(A + X ^ 2) ≤ √(A + Y ^ 2) + |X - Y| := by
    intro X Y
    set q := √(A + Y ^ 2)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q ^ 2 = A + Y ^ 2 := Real.sq_sqrt (by positivity)
    have hYq : |Y| ≤ q := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hprod : Y * (X - Y) ≤ |Y| * |X - Y| := by rw [← abs_mul]; exact le_abs_self _
    have h3 : |Y| * |X - Y| ≤ q * |X - Y| := mul_le_mul_of_nonneg_right hYq (abs_nonneg _)
    rw [← Real.sqrt_sq (add_nonneg hq0 (abs_nonneg (X - Y)))]
    refine Real.sqrt_le_sqrt ?_
    have : (X - Y) ^ 2 = |X - Y| ^ 2 := (sq_abs _).symm
    nlinarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [key X Y]
  · have := key Y X; rw [abs_sub_comm] at this; linarith

/-- Adam sensitivity: with a shared preceding state (`g_s = g'_s`, `s < t`) and all gradients
of norm `≤ G`, `‖u_t - u'_t‖ ≤ κ_t ‖g_t - g'_t‖` with
`κ_t = (a_{t,t} + √b_{t,t} min{G/ε, √(∑ a²/b)})/ε` (`eq:adam_update_difference`). -/
theorem adam_sensitivity (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (g g' : ℕ → ι → ℝ) (t : ℕ) (hgg : ∀ s < t, g s = g' s)
    (hg : ∀ s ≤ t, l2norm (g s) ≤ G) (hg' : l2norm (g' t) ≤ G) :
    l2norm (adamUpdate β₁ β₂ ε g t - adamUpdate β₁ β₂ ε g' t)
      ≤ adamKappa β₁ β₂ G ε t * l2norm (g t - g' t) := by
  have hG : 0 ≤ G := (l2norm_nonneg _).trans hg'
  have hC0 : 0 ≤ adamConst β₁ β₂ G ε t := by
    unfold adamConst; split_ifs
    · positivity
    · exact le_min (by positivity) (Real.sqrt_nonneg _)
  have hgall' : ∀ s ≤ t, l2norm (g' s) ≤ G := by
    intro s hs
    rcases Nat.lt_or_ge s t with h | h
    · rw [← hgg s h]; exact hg s hs
    · rw [le_antisymm hs h]; exact hg'
  have ha := momentWeight_nonneg hβ₁0 hβ₁1 t t
  have hb := momentWeight_nonneg hβ₂0 hβ₂1 t t
  have hκ : 0 ≤ adamKappa β₁ β₂ G ε t := by unfold adamKappa; positivity
  refine l2norm_le_of_abs_le hκ fun j => ?_
  simp only [Pi.sub_apply]
  set C := adamConst β₁ β₂ G ε t
  set a := momentWeight β₁ t t
  set b := momentWeight β₂ t t
  set Δ := g t j - g' t j
  -- shared history
  set A := ∑ s ∈ range t, momentWeight β₂ t s * g s j ^ 2
  have hA : 0 ≤ A := sum_nonneg fun s _ => mul_nonneg (momentWeight_nonneg hβ₂0 hβ₂1 t s)
    (sq_nonneg _)
  set M := ∑ s ∈ range t, momentWeight β₁ t s * g s j
  have hm : ∑ s ∈ range (t + 1), momentWeight β₁ t s * g s j = M + a * g t j := by
    rw [sum_range_succ]
  have hm' : ∑ s ∈ range (t + 1), momentWeight β₁ t s * g' s j = M + a * g' t j := by
    rw [sum_range_succ]; congr 1
    exact sum_congr rfl fun s hs => by rw [hgg s (mem_range.mp hs)]
  have hv : ∑ s ∈ range (t + 1), momentWeight β₂ t s * g s j ^ 2 = A + (√b * g t j) ^ 2 := by
    rw [sum_range_succ, mul_pow, Real.sq_sqrt hb]
  have hv' : ∑ s ∈ range (t + 1), momentWeight β₂ t s * g' s j ^ 2
      = A + (√b * g' t j) ^ 2 := by
    rw [sum_range_succ, mul_pow, Real.sq_sqrt hb]; congr 1
    exact sum_congr rfl fun s hs => by rw [hgg s (mem_range.mp hs)]
  have hu' := adam_coord_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g' t hgall' j
  rw [adamUpdate_eq, hm', hv'] at hu'
  rw [adamUpdate_eq, adamUpdate_eq, hm, hm', hv, hv']
  set p := √(A + (√b * g t j) ^ 2)
  set p' := √(A + (√b * g' t j) ^ 2)
  set u' := (M + a * g' t j) / (p' + ε)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hp' : 0 ≤ p' := Real.sqrt_nonneg _
  have hden : 0 < p + ε := by positivity
  have hden' : 0 < p' + ε := by positivity
  have hdiff : |p - p'| ≤ √b * |Δ| := by
    have := abs_sqrt_add_sq_sub_le hA (√b * g t j) (√b * g' t j)
    rwa [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg b)] at this
  have hid : (M + a * g t j) / (p + ε) - u'
      = (a * Δ + u' * (p' - p)) / (p + ε) := by
    have hu'def : u' * (p' + ε) = M + a * g' t j := by
      simp only [u']; field_simp
    have hΔ : Δ = g t j - g' t j := rfl
    rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
    linear_combination (-1 : ℝ) * hu'def - a * hΔ
  rw [hid, abs_div, abs_of_pos hden]
  have hnum : |a * Δ + u' * (p' - p)| ≤ (a + √b * C) * |Δ| := by
    calc |a * Δ + u' * (p' - p)| ≤ |a * Δ| + |u' * (p' - p)| := abs_add_le _ _
      _ = a * |Δ| + |u'| * |p - p'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_sub_comm p' p]
      _ ≤ a * |Δ| + C * (√b * |Δ|) := by
          gcongr
      _ = (a + √b * C) * |Δ| := by ring
  calc |a * Δ + u' * (p' - p)| / (p + ε)
      ≤ |a * Δ + u' * (p' - p)| / ε :=
        div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith)
    _ ≤ (a + √b * C) * |Δ| / ε := div_le_div_of_nonneg_right hnum hε.le
    _ = adamKappa β₁ β₂ G ε t * |Δ| := by unfold adamKappa; ring

/-- Adam row of `prop:optimizer_updates`. -/
theorem adam_row (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (g : ℕ → ι → ℝ) (hg : ∀ t, l2norm (g t) ≤ G) (t : ℕ) :
    (∀ j, |adamUpdate β₁ β₂ ε g t j| ≤ adamConst β₁ β₂ G ε t) ∧
    l2norm (adamUpdate β₁ β₂ ε g t) ≤ adamNormConst β₁ β₂ G ε (Fintype.card ι) t ∧
    ∀ g' : ℕ → ι → ℝ, (∀ s < t, g s = g' s) → l2norm (g' t) ≤ G →
      l2norm (adamUpdate β₁ β₂ ε g t - adamUpdate β₁ β₂ ε g' t)
        ≤ adamKappa β₁ β₂ G ε t * l2norm (g t - g' t) :=
  ⟨adam_coord_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t (fun s _ => hg s),
    adam_norm_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t (fun s _ => hg s),
    fun g' hgg hg' => adam_sensitivity hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g g' t hgg (fun s _ => hg s) hg'⟩

end Adam

/-! ### signSGD -/

section Sign

variable {ι : Type*} [Fintype ι]

lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- signSGD magnitude: `‖sign(g)‖ ≤ √d`. -/
theorem sign_norm_le (g : ι → ℝ) : l2norm (signUpdate g) ≤ √(Fintype.card ι) := by
  have h := l2norm_sq_le_of_forall_abs_le (x := signUpdate g) (c := 1)
    (fun j => abs_sign_le_one (g j))
  rw [one_pow, mul_one] at h
  exact Real.le_sqrt_of_sq_le h

/-- signSGD has no finite uniform sensitivity constant ("κ_t = +∞"): for every `G > 0` and
every real `κ`, there are gradients of norm `≤ G` (`h e_j` and `-h e_j`) with
`‖sign g - sign g'‖ > κ ‖g - g'‖`. -/
theorem sign_not_lipschitz [Nonempty ι] [DecidableEq ι] {G : ℝ} (hG : 0 < G) (κ : ℝ) :
    ∃ g g' : ι → ℝ, l2norm g ≤ G ∧ l2norm g' ≤ G ∧
      κ * l2norm (g - g') < l2norm (signUpdate g - signUpdate g') := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  set h := min G (1 / (|κ| + 1))
  have hk : 0 < |κ| + 1 := by positivity
  have hh : 0 < h := lt_min hG (by positivity)
  have hhG : h ≤ G := min_le_left _ _
  have hhk : h ≤ 1 / (|κ| + 1) := min_le_right _ _
  refine ⟨fun i => if i = j then h else 0, fun i => if i = j then -h else 0, ?_, ?_, ?_⟩
  · rw [l2norm_single, abs_of_pos hh]; exact hhG
  · rw [l2norm_single, abs_neg, abs_of_pos hh]; exact hhG
  · have e1 : ((fun i => if i = j then h else 0) - fun i => if i = j then -h else 0)
        = fun i => if i = j then 2 * h else 0 := by
      funext i; simp only [Pi.sub_apply]; split_ifs <;> ring
    have e2 : (signUpdate (fun i => if i = j then h else 0)
        - signUpdate fun i => if i = j then -h else 0) = fun i => if i = j then 2 else 0 := by
      funext i; simp only [Pi.sub_apply, signUpdate]
      split_ifs
      · rw [Real.sign_of_pos hh, Real.sign_of_neg (neg_lt_zero.mpr hh)]; norm_num
      · simp
    rw [e1, e2, l2norm_single, l2norm_single, abs_of_pos (by positivity : (0:ℝ) < 2 * h)]
    have : κ * h < 1 := by
      calc κ * h ≤ |κ| * h := mul_le_mul_of_nonneg_right (le_abs_self κ) hh.le
        _ ≤ |κ| * (1 / (|κ| + 1)) := mul_le_mul_of_nonneg_left hhk (abs_nonneg κ)
        _ < 1 := by rw [mul_one_div, div_lt_one hk]; linarith
    rw [abs_two]; nlinarith

end Sign

end

end EMA
