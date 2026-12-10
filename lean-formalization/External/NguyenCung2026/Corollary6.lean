/-
Corollary 6 of `nguyencung2026algorithmic` (real-valued, `[0,B]`-valued losses), i.e. step (a)
of the proof of `thm:independent_exposure_bound`, proved from the formalized Theorem 1
(`EMA.stability_tail`) and a Bernstein inequality (`EMA.bernstein_two_sided`).

`stabilityConcentration_holds` : for every probability measure `P` and every `N ≥ 1`,
`StabilityConcentration P N` holds: for every jointly measurable `F(S,z) ∈ [0,B]` with
coordinatewise uniform stability constants `ε_i` and every `δ ∈ (0,1)`,

  `P^N{ |∫F(S,z)dP(z) - N⁻¹∑_j F(S,S_j)| > 84 p_δ (N⁻¹∑ε_i²)^{1/2} + B√(p_δ/N) + 2Bp_δ/N } ≤ δ`,

with `p_δ = log(e²/δ)`.

Proof (the reference's): `g_i(S) = E_{Z'_i}[Ψ(S^{(i)}) - F(S^{(i)}, Z_i)]` with `Ψ(S) = ∫ F(S,z) dP`;
`|Δ(S) - N⁻¹∑g_i(S)| ≤ 2 N⁻¹∑ε_i ≤ 2ε_rms` pointwise; `k(y) = E F̄ - F̄(y)` with
`F̄(y) = E_{S'} F(S', y)`, `h_i = g_i - k(Z_i)`, which satisfies both centering conditions
(Fubini) and has sensitivities `γ_{ij} = 2ε_j`, so `‖Ω‖_F ≤ 2N ε_rms`; Theorem 1 with the Markov
order `max{p_δ, 3}` controls `N⁻¹∑h_i`, Bernstein controls `N⁻¹∑k(Z_i)` (variance `≤ B²/4`), and
the failure probabilities add up to at most `δ = e² e^{-p_δ}`.
-/
import External.NguyenCung2026.StabilityMoment
import External.NguyenCung2026.Bernstein
import EMA.Generalization.ExposureHighProbability

namespace EMA

open MeasureTheory Finset Filter

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}

lemma nonempty_of_isProbabilityMeasure' (P : Measure 𝒵) [IsProbabilityMeasure P] :
    Nonempty 𝒵 := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := measure_univ (μ := P)
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
  exact zero_ne_one this

lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa [Real.norm_eq_abs] using this

/-- The numerical tail estimate: `(30 r/(83 p))^r ≤ (e² - 2) e^{-p}` with `r = max{p, 3}`,
for `p ≥ 2`. -/
lemma cor6_numeric {p : ℝ} (hp : 2 ≤ p) :
    (30 * max p 3 / (83 * p)) ^ (max p 3) ≤ (Real.exp 2 - 2) * Real.exp (-p) := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hE : 1 ≤ Real.exp 2 - 2 := by rw [hexp2]; nlinarith
  have hp0 : 0 < p := by linarith
  rcases le_or_gt 3 p with h3 | h3
  · rw [max_eq_left h3]
    have e : 30 * p / (83 * p) = 30 / 83 := by field_simp
    rw [e]
    have hc : (30 : ℝ) / 83 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      nlinarith
    calc ((30 : ℝ) / 83) ^ p ≤ (Real.exp (-1)) ^ p :=
          Real.rpow_le_rpow (by norm_num) hc hp0.le
      _ = Real.exp (-p) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ (Real.exp 2 - 2) * Real.exp (-p) := by
          have := Real.exp_pos (-p); nlinarith
  · rw [max_eq_right h3.le]
    rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : 30 * ((3 : ℕ) : ℝ) / (83 * p) ≤ 90 / 166 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
    have h2 : (30 * ((3 : ℕ) : ℝ) / (83 * p)) ^ 3 ≤ (90 / 166 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have h3' : Real.exp (-3) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
    have h4 : (90 / 166 : ℝ) ^ 3 ≤ (Real.exp 2 - 2) * Real.exp (-3) := by
      rw [Real.exp_neg, hexp2, hexp3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have a1 : Real.exp 1 ^ 3 ≤ 21 := by nlinarith
      have a2 : 7 ≤ Real.exp 1 ^ 2 := by nlinarith
      norm_num
      nlinarith
    calc (30 * ((3 : ℕ) : ℝ) / (83 * p)) ^ 3 ≤ (90 / 166 : ℝ) ^ 3 := h2
      _ ≤ (Real.exp 2 - 2) * Real.exp (-3) := h4
      _ ≤ (Real.exp 2 - 2) * Real.exp (-p) := mul_le_mul_of_nonneg_left h3' (by linarith)

variable (P : Measure 𝒵) [IsProbabilityMeasure P] (F : (Fin N → 𝒵) → 𝒵 → ℝ)

/-- `Ψ(S) = ∫ F(S, z) dP(z)`. -/
def cor6Pop (S : Fin N → 𝒵) : ℝ := ∫ z, F S z ∂P

/-- `g_i(S) = E_{Z'}[Ψ(S^{(i)}) - F(S^{(i)}, S_i)]`, `S^{(i)} = pw {i} Z' S`. -/
def cor6G (i : Fin N) (S : Fin N → 𝒵) : ℝ :=
  ∫ z, (cor6Pop P F (pw {i} z S) - F (pw {i} z S) (S i)) ∂(dataLaw P N)

/-- `F̄(y) = E_{S'} F(S', y)`. -/
def cor6Bar (y : 𝒵) : ℝ := ∫ S, F S y ∂(dataLaw P N)

/-- `k(y) = E F̄ - F̄(y)`. -/
def cor6K (y : 𝒵) : ℝ := (∫ y', cor6Bar P F y' ∂P) - cor6Bar P F y

/-- `h_i(S) = g_i(S) - k(S_i)`. -/
def cor6H (i : Fin N) (S : Fin N → 𝒵) : ℝ := cor6G P F i S - cor6K P F (S i)

variable {P F}

lemma pw_single_pw_single (i : Fin N) (a b s : Fin N → 𝒵) : pw {i} a (pw {i} b s) = pw {i} a s := by
  funext j; by_cases h : j = i <;> simp [pw, h]

lemma pw_single_pw_compl (i : Fin N) (a b s : Fin N → 𝒵) : pw {i} a (pw {i}ᶜ b s) = pw {i} a b := by
  funext j; by_cases h : j = i <;> simp [pw, h]

lemma pw_single_apply (i : Fin N) (a s : Fin N → 𝒵) : pw {i} a s i = a i := by simp [pw]

lemma pw_compl_apply (i : Fin N) (a s : Fin N → 𝒵) : pw {i}ᶜ a s i = s i := by simp [pw]

section Props

variable (hF : Measurable (Function.uncurry F)) {B : ℝ} (hB : ∀ S z, 0 ≤ F S z ∧ F S z ≤ B)
include hF hB

lemma cor6_FS_meas (S : Fin N → 𝒵) : Measurable (F S) := hF.comp measurable_prodMk_left

lemma cor6_FS_int (S : Fin N → 𝒵) : Integrable (F S) P :=
  Integrable.of_bound (cor6_FS_meas hF hB S).aestronglyMeasurable B
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB S z).1]; exact (hB S z).2)

omit hB in
lemma cor6Pop_meas : Measurable (cor6Pop P F) :=
  (hF.stronglyMeasurable.integral_prod_right (ν := P)).measurable

lemma cor6Pop_bounds (S : Fin N → 𝒵) : 0 ≤ cor6Pop P F S ∧ cor6Pop P F S ≤ B := by
  refine ⟨integral_nonneg fun z => (hB S z).1, ?_⟩
  calc cor6Pop P F S ≤ ∫ _z, B ∂P := integral_mono (cor6_FS_int (P := P) hF hB S) (integrable_const B)
        fun z => (hB S z).2
    _ = B := by simp

omit hB in
lemma cor6_G_meas2 (i : Fin N) : Measurable fun x : (Fin N → 𝒵) × (Fin N → 𝒵) =>
    cor6Pop P F (pw {i} x.2 x.1) - F (pw {i} x.2 x.1) (x.1 i) := by
  have hpw : Measurable fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw {i} x.2 x.1 :=
    (mp_pw P {i}).measurable
  exact ((cor6Pop_meas (P := P) hF).comp hpw).sub
    (hF.comp (hpw.prodMk ((measurable_pi_apply i).comp measurable_fst)))

lemma cor6_G_bound (i : Fin N) (S z : Fin N → 𝒵) :
    |cor6Pop P F (pw {i} z S) - F (pw {i} z S) (S i)| ≤ B := by
  have h1 := cor6Pop_bounds (P := P) hF hB (pw {i} z S)
  have h2 := hB (pw {i} z S) (S i)
  rw [abs_le]; constructor <;> linarith

lemma cor6_G_int (i : Fin N) (S : Fin N → 𝒵) :
    Integrable (fun z => cor6Pop P F (pw {i} z S) - F (pw {i} z S) (S i)) (dataLaw P N) :=
  Integrable.of_bound ((cor6_G_meas2 (P := P) hF i).comp measurable_prodMk_left).aestronglyMeasurable B
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact cor6_G_bound (P := P) hF hB i S z)

omit hB in
lemma cor6G_meas (i : Fin N) : Measurable (cor6G P F i) := by
  have := StronglyMeasurable.integral_prod_right (ν := dataLaw P N)
    (f := fun S z => cor6Pop P F (pw {i} z S) - F (pw {i} z S) (S i))
    (cor6_G_meas2 (P := P) hF i).stronglyMeasurable
  exact this.measurable

lemma cor6G_abs (i : Fin N) (S : Fin N → 𝒵) : |cor6G P F i S| ≤ B :=
  abs_integral_le_of_abs_le fun z => cor6_G_bound (P := P) hF hB i S z

omit hB in
lemma cor6Bar_meas : Measurable (cor6Bar P F) := by
  have h : Measurable (Function.uncurry fun (y : 𝒵) (S : Fin N → 𝒵) => F S y) :=
    hF.comp measurable_swap
  exact (h.stronglyMeasurable.integral_prod_right (ν := dataLaw P N)).measurable

lemma cor6Bar_bounds (y : 𝒵) : 0 ≤ cor6Bar P F y ∧ cor6Bar P F y ≤ B := by
  have hint : Integrable (fun S => F S y) (dataLaw P N) :=
    Integrable.of_bound (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB S y).1]; exact (hB S y).2)
  refine ⟨integral_nonneg fun S => (hB S y).1, ?_⟩
  calc cor6Bar P F y ≤ ∫ _S, B ∂(dataLaw P N) := integral_mono hint (integrable_const B)
        fun S => (hB S y).2
    _ = B := by simp

lemma cor6Bar_int : Integrable (cor6Bar P F) P :=
  Integrable.of_bound (cor6Bar_meas (P := P) hF).aestronglyMeasurable B
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cor6Bar_bounds (P := P) hF hB y).1]
      exact (cor6Bar_bounds (P := P) hF hB y).2)

omit hB in
lemma cor6K_meas : Measurable (cor6K P F) := measurable_const.sub (cor6Bar_meas (P := P) hF)

lemma cor6K_abs (y : 𝒵) : |cor6K P F y| ≤ B := by
  have hc : 0 ≤ ∫ y', cor6Bar P F y' ∂P ∧ ∫ y', cor6Bar P F y' ∂P ≤ B := by
    refine ⟨integral_nonneg fun y' => (cor6Bar_bounds (P := P) hF hB y').1, ?_⟩
    calc ∫ y', cor6Bar P F y' ∂P ≤ ∫ _y', B ∂P :=
          integral_mono (cor6Bar_int (P := P) hF hB) (integrable_const B) fun y' => (cor6Bar_bounds (P := P) hF hB y').2
      _ = B := by simp
  have := cor6Bar_bounds (P := P) hF hB y
  unfold cor6K; rw [abs_le]; constructor <;> linarith

lemma cor6K_int : Integrable (cor6K P F) P :=
  (integrable_const _).sub (cor6Bar_int (P := P) hF hB)

lemma cor6K_mean : ∫ y, cor6K P F y ∂P = 0 := by
  unfold cor6K
  rw [integral_sub (integrable_const _) (cor6Bar_int (P := P) hF hB), integral_const]
  simp

/-- Popoviciu: `E k² ≤ (B/2)²`. -/
lemma cor6K_var : ∫ y, cor6K P F y ^ 2 ∂P ≤ (B / 2) ^ 2 := by
  set c := ∫ y', cor6Bar P F y' ∂P with hc
  have hbar := cor6Bar_int (P := P) hF hB
  have hbar2 : Integrable (fun y => cor6Bar P F y ^ 2) P :=
    Integrable.of_bound ((cor6Bar_meas (P := P) hF).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (cor6Bar_bounds (P := P) hF hB y).1]
        exact pow_le_pow_left₀ (cor6Bar_bounds (P := P) hF hB y).1 (cor6Bar_bounds (P := P) hF hB y).2 2)
  have hpt : ∀ y, cor6K P F y ^ 2 = (cor6Bar P F y - B / 2) ^ 2 - (c - B / 2) * (2 * cor6Bar P F y - c - B / 2) := by
    intro y; unfold cor6K; rw [← hc]; ring
  have hle : ∀ y, (cor6Bar P F y - B / 2) ^ 2 ≤ (B / 2) ^ 2 := by
    intro y
    have := cor6Bar_bounds (P := P) hF hB y
    exact sq_le_sq' (by linarith) (by linarith)
  have i1 : Integrable (fun y => (cor6Bar P F y - B / 2) ^ 2) P := by
    have := (hbar2.sub (hbar.const_mul B)).add (integrable_const ((B / 2) ^ 2))
    exact this.congr (Eventually.of_forall fun y => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have i2 : Integrable (fun y => (c - B / 2) * (2 * cor6Bar P F y - c - B / 2)) P := by
    have := ((hbar.const_mul 2).sub (integrable_const (c + B / 2))).const_mul (c - B / 2)
    exact this.congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have e2 : ∫ y, (c - B / 2) * (2 * cor6Bar P F y - c - B / 2) ∂P = (c - B / 2) ^ 2 := by
    rw [integral_const_mul]
    have : ∫ y, (2 * cor6Bar P F y - c - B / 2) ∂P = c - B / 2 := by
      have := integral_sub (hbar.const_mul 2) (integrable_const (c + B / 2)) (μ := P)
      simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at this
      rw [show (fun y => 2 * cor6Bar P F y - c - B / 2) = fun y => 2 * cor6Bar P F y - (c + B / 2)
        by funext y; ring, this, ← hc]; ring
    rw [this]; ring
  calc ∫ y, cor6K P F y ^ 2 ∂P
      = ∫ y, ((cor6Bar P F y - B / 2) ^ 2 - (c - B / 2) * (2 * cor6Bar P F y - c - B / 2)) ∂P :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = ∫ y, (cor6Bar P F y - B / 2) ^ 2 ∂P - (c - B / 2) ^ 2 := by rw [integral_sub i1 i2, e2]
    _ ≤ ∫ _y, (B / 2) ^ 2 ∂P - 0 :=
        sub_le_sub (integral_mono i1 (integrable_const _) hle) (sq_nonneg _)
    _ = (B / 2) ^ 2 := by simp

omit hB in
lemma cor6H_meas (i : Fin N) : Measurable (cor6H P F i) :=
  (cor6G_meas (P := P) hF i).sub ((cor6K_meas (P := P) hF).comp (measurable_pi_apply i))

lemma cor6H_abs (i : Fin N) (S : Fin N → 𝒵) : |cor6H P F i S| ≤ 2 * B := by
  unfold cor6H
  have h1 := cor6G_abs (P := P) hF hB i S
  have h2 := cor6K_abs (P := P) hF hB (S i)
  calc |cor6G P F i S - cor6K P F (S i)| ≤ |cor6G P F i S| + |cor6K P F (S i)| := abs_sub _ _
    _ ≤ 2 * B := by linarith

/-- `∫ F(w, Z_i) dP^N = Ψ(w)`. -/
lemma cor6_marginal (i : Fin N) (w : Fin N → 𝒵) :
    ∫ z, F w (z i) ∂(dataLaw P N) = cor6Pop P F w := by
  have := integral_comp_mpE (measurePreserving_eval (μ := fun _ : Fin N => P) i)
    (g := F w) (cor6_FS_int (P := P) hF hB w).aestronglyMeasurable
  exact this

/-- `E[h_i | S_{-i}] = 0` (everywhere). -/
theorem cor6H_intOut_single (i : Fin N) (s : Fin N → 𝒵) :
    intOut P {i} (cor6H P F i) s = 0 := by
  set ν := dataLaw P N
  unfold intOut cor6H
  have hk : ∫ z, cor6K P F (pw {i} z s i) ∂ν = 0 := by
    simp only [pw_single_apply]
    rw [integral_comp_mpE (measurePreserving_eval (μ := fun _ : Fin N => P) i)
      (g := cor6K P F) (cor6K_meas (P := P) hF).aestronglyMeasurable, cor6K_mean (P := P) hF hB]
  have hGint : Integrable (fun z => cor6G P F i (pw {i} z s)) ν :=
    Integrable.of_bound ((cor6G_meas (P := P) hF i).comp ((mp_pw P {i}).measurable.comp
      measurable_prodMk_left)).aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact cor6G_abs (P := P) hF hB i _)
  have hKint : Integrable (fun z => cor6K P F (pw {i} z s i)) ν :=
    Integrable.of_bound ((cor6K_meas (P := P) hF).comp ((measurable_pi_apply i).comp
      ((mp_pw P {i}).measurable.comp measurable_prodMk_left))).aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact cor6K_abs (P := P) hF hB _)
  rw [integral_sub hGint hKint, hk, sub_zero]
  -- `g_i(S^{(i)}) = ∫ Ψ(pw {i} z' s) - F(pw {i} z' s, z_i) dz'`
  have hg : ∀ z, cor6G P F i (pw {i} z s)
      = ∫ z', (cor6Pop P F (pw {i} z' s) - F (pw {i} z' s) (z i)) ∂ν := by
    intro z
    unfold cor6G
    simp only [pw_single_pw_single, pw_single_apply]
    rfl
  simp_rw [hg]
  set H : (Fin N → 𝒵) × (Fin N → 𝒵) → ℝ :=
    fun x => cor6Pop P F (pw {i} x.2 s) - F (pw {i} x.2 s) (x.1 i) with hH
  have hHm : Measurable H := by
    have hpw : Measurable fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw {i} x.2 s :=
      (mp_pw P {i}).measurable.comp (measurable_const.prodMk measurable_snd)
    exact ((cor6Pop_meas (P := P) hF).comp hpw).sub
      (hF.comp (hpw.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  have hHint : Integrable H (ν.prod ν) :=
    Integrable.of_bound hHm.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      have h1 := cor6Pop_bounds (P := P) hF hB (pw {i} x.2 s)
      have h2 := hB (pw {i} x.2 s) (x.1 i)
      rw [abs_le]; constructor <;> linarith)
  have hswap := integral_integral_swap (f := fun z z' => H (z, z')) hHint
  simp only [hH] at hswap
  rw [hswap]
  have hinner : ∀ z' : Fin N → 𝒵,
      ∫ z, (cor6Pop P F (pw {i} z' s) - F (pw {i} z' s) (z i)) ∂ν = 0 := by
    intro z'
    have hFi : Integrable (fun z : Fin N → 𝒵 => F (pw {i} z' s) (z i)) ν := by
      have := (measurePreserving_eval (μ := fun _ : Fin N => P) i).integrable_comp
        (cor6_FS_int (P := P) hF hB (pw {i} z' s)).aestronglyMeasurable
      exact this.mpr (cor6_FS_int (P := P) hF hB _)
    rw [integral_sub (integrable_const _) hFi, integral_const, cor6_marginal (P := P) hF hB i]
    simp
  simp_rw [hinner]
  simp

/-- `E[h_i | Z_i] = 0` (everywhere). -/
theorem cor6H_intOut_compl (i : Fin N) (s : Fin N → 𝒵) :
    intOut P {i}ᶜ (cor6H P F i) s = 0 := by
  set ν := dataLaw P N
  unfold intOut cor6H
  simp only [pw_compl_apply]
  have hGint : Integrable (fun z => cor6G P F i (pw {i}ᶜ z s)) ν :=
    Integrable.of_bound ((cor6G_meas (P := P) hF i).comp ((mp_pw P {i}ᶜ).measurable.comp
      measurable_prodMk_left)).aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact cor6G_abs (P := P) hF hB i _)
  rw [integral_sub hGint (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  have hg : ∀ z, cor6G P F i (pw {i}ᶜ z s)
      = ∫ z', (cor6Pop P F (pw {i} z' z) - F (pw {i} z' z) (s i)) ∂ν := by
    intro z
    unfold cor6G
    simp only [pw_single_pw_compl, pw_compl_apply]
    rfl
  simp_rw [hg]
  set Hc : (Fin N → 𝒵) → ℝ := fun w => cor6Pop P F w - F w (s i) with hHc
  have hHcm : Measurable Hc :=
    (cor6Pop_meas (P := P) hF).sub (hF.comp (measurable_id.prodMk measurable_const))
  have hHcb : ∀ w, |Hc w| ≤ B := by
    intro w
    have h1 := cor6Pop_bounds (P := P) hF hB w
    have h2 := hB w (s i)
    simp only [hHc]; rw [abs_le]; constructor <;> linarith
  have hHcint : Integrable Hc ν := Integrable.of_bound hHcm.aestronglyMeasurable B
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHcb w)
  have hcomp : Integrable (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => Hc (pw {i} x.2 x.1)) (ν.prod ν) :=
    ((mp_pw P {i}).integrable_comp hHcint.aestronglyMeasurable).mpr hHcint
  have e1 : ∫ z, ∫ z', (cor6Pop P F (pw {i} z' z) - F (pw {i} z' z) (s i)) ∂ν ∂ν
      = ∫ w, Hc w ∂ν := by
    rw [← integral_comp_mpE (mp_pw P {i}) hHcint.aestronglyMeasurable,
      integral_prod _ hcomp]
  rw [e1]
  have hFsi : Integrable (fun w => F w (s i)) ν :=
    Integrable.of_bound (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB w (s i)).1]; exact (hB w (s i)).2)
  have hPopint : Integrable (cor6Pop P F) ν :=
    Integrable.of_bound (cor6Pop_meas (P := P) hF).aestronglyMeasurable B
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cor6Pop_bounds (P := P) hF hB w).1]
        exact (cor6Pop_bounds (P := P) hF hB w).2)
  have e2 : ∫ w, Hc w ∂ν = ∫ w, cor6Pop P F w ∂ν - cor6Bar P F (s i) := by
    simp only [hHc]; rw [integral_sub hPopint hFsi]; rfl
  have e3 : ∫ w, cor6Pop P F w ∂ν = ∫ y', cor6Bar P F y' ∂P := by
    unfold cor6Pop cor6Bar
    have hint : Integrable (Function.uncurry F) (ν.prod P) :=
      Integrable.of_bound hF.aestronglyMeasurable B (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Function.uncurry_def, abs_of_nonneg (hB x.1 x.2).1]
        exact (hB x.1 x.2).2)
    exact integral_integral_swap hint
  rw [e2, e3]
  unfold cor6K
  ring

/-- Sensitivity of `h_i` in coordinate `j ≠ i`: `2ε_j`. -/
theorem cor6H_sens {ε : Fin N → ℝ}
    (hstab : ∀ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ∀ z, |F S z - F S' z| ≤ ε i)
    (i j : Fin N) (hij : i ≠ j) (s s' : Fin N → 𝒵) (hss : ∀ k, k ≠ j → s k = s' k) :
    |cor6H P F i s - cor6H P F i s'| ≤ 2 * ε j := by
  set ν := dataLaw P N
  have hsi : s i = s' i := hss i hij
  unfold cor6H
  rw [hsi, sub_sub_sub_cancel_right]
  unfold cor6G
  rw [← integral_sub (cor6_G_int (P := P) hF hB i s) (cor6_G_int (P := P) hF hB i s')]
  refine abs_integral_le_of_abs_le fun z => ?_
  have hagree : ∀ k, k ≠ j → pw {i} z s k = pw {i} z s' k := by
    intro k hk; by_cases h : k = i <;> simp [pw, h, hss k hk]
  have hpop : |cor6Pop P F (pw {i} z s) - cor6Pop P F (pw {i} z s')| ≤ ε j := by
    unfold cor6Pop
    rw [← integral_sub (cor6_FS_int (P := P) hF hB _) (cor6_FS_int (P := P) hF hB _)]
    exact abs_integral_le_of_abs_le fun y => hstab j _ _ hagree y
  have hFF := hstab j _ _ hagree (s' i)
  rw [hsi]
  calc |cor6Pop P F (pw {i} z s) - F (pw {i} z s) (s' i)
        - (cor6Pop P F (pw {i} z s') - F (pw {i} z s') (s' i))|
      = |(cor6Pop P F (pw {i} z s) - cor6Pop P F (pw {i} z s'))
          - (F (pw {i} z s) (s' i) - F (pw {i} z s') (s' i))| := by ring_nf
    _ ≤ |cor6Pop P F (pw {i} z s) - cor6Pop P F (pw {i} z s')|
          + |F (pw {i} z s) (s' i) - F (pw {i} z s') (s' i)| := abs_sub _ _
    _ ≤ 2 * ε j := by linarith

/-- `|Ψ(S) - F(S, S_i) - g_i(S)| ≤ 2ε_i`. -/
theorem cor6_D_bound {ε : Fin N → ℝ}
    (hstab : ∀ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ∀ z, |F S z - F S' z| ≤ ε i)
    (i : Fin N) (S : Fin N → 𝒵) :
    |cor6Pop P F S - F S (S i) - cor6G P F i S| ≤ 2 * ε i := by
  set ν := dataLaw P N
  have e : cor6Pop P F S - F S (S i) - cor6G P F i S
      = ∫ z, ((cor6Pop P F S - F S (S i))
          - (cor6Pop P F (pw {i} z S) - F (pw {i} z S) (S i))) ∂ν := by
    rw [integral_sub (integrable_const _) (cor6_G_int (P := P) hF hB i S), integral_const]
    simp [cor6G]
  rw [e]
  refine abs_integral_le_of_abs_le fun z => ?_
  have hagree : ∀ k, k ≠ i → S k = pw {i} z S k := by
    intro k hk; simp [pw, hk]
  have hpop : |cor6Pop P F S - cor6Pop P F (pw {i} z S)| ≤ ε i := by
    unfold cor6Pop
    rw [← integral_sub (cor6_FS_int (P := P) hF hB _) (cor6_FS_int (P := P) hF hB _)]
    exact abs_integral_le_of_abs_le fun y => hstab i _ _ hagree y
  have hFF := hstab i _ _ hagree (S i)
  calc |cor6Pop P F S - F S (S i) - (cor6Pop P F (pw {i} z S) - F (pw {i} z S) (S i))|
      = |(cor6Pop P F S - cor6Pop P F (pw {i} z S)) - (F S (S i) - F (pw {i} z S) (S i))| := by
        ring_nf
    _ ≤ |cor6Pop P F S - cor6Pop P F (pw {i} z S)| + |F S (S i) - F (pw {i} z S) (S i)| :=
        abs_sub _ _
    _ ≤ 2 * ε i := by linarith

end Props

/-- `N⁻¹ ∑ ε_i ≤ (N⁻¹ ∑ ε_i²)^{1/2}`. -/
lemma mean_le_rms [NeZero N] (ε : Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ i, ε i ≤ √((N : ℝ)⁻¹ * ∑ i, ε i ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rcases le_or_gt ((N : ℝ)⁻¹ * ∑ i, ε i) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := ε)
  rw [card_univ, Fintype.card_fin] at hcs
  rw [mul_pow, inv_pow]
  calc ((N : ℝ) ^ 2)⁻¹ * (∑ i, ε i) ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * (N * ∑ i, ε i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ i, ε i ^ 2 := by field_simp

/-- `‖Ω‖_F ≤ 2 N ε_rms` for `γ_{ij} = 2ε_j`. -/
lemma frob_le_rms [NeZero N] (ε : Fin N → ℝ) :
    frob (fun _ j => 2 * ε j) ≤ 2 * N * √((N : ℝ)⁻¹ * ∑ i, ε i ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : ∑ i : Fin N, ∑ j ∈ univ.erase i, (2 * ε j) ^ 2 ≤ N * (4 * ∑ j, ε j ^ 2) := by
    calc ∑ i : Fin N, ∑ j ∈ univ.erase i, (2 * ε j) ^ 2 ≤ ∑ _i : Fin N, ∑ j, (2 * ε j) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
            fun j _ _ => sq_nonneg _
      _ = N * (4 * ∑ j, ε j ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have h2 : 2 * (N : ℝ) * √((N : ℝ)⁻¹ * ∑ i, ε i ^ 2) = √(N * (4 * ∑ j, ε j ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * N), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp; ring
  unfold frob
  rw [h2]
  exact Real.sqrt_le_sqrt h1

/-- **Corollary 6 of `nguyencung2026algorithmic`** (real-valued, `[0,B]`-valued losses):
`StabilityConcentration P N` holds for every probability measure `P` and every `N ≥ 1`. -/
theorem stabilityConcentration_holds (P : Measure 𝒵) [IsProbabilityMeasure P] [NeZero N] :
    StabilityConcentration P N := by
  intro F B ε δ hF hB hstab hδ0 hδ1
  set ν := dataLaw P N with hν
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure' P
  have hB0 : 0 ≤ B := (hB (fun _ => z0) z0).1.trans (hB _ _).2
  have hε0 : ∀ j, 0 ≤ ε j := fun j => by
    have := hstab j (fun _ => z0) (fun _ => z0) (fun _ _ => rfl) z0
    simpa using this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set p := pDelta δ with hp
  have hp2 : 2 ≤ p := by
    rw [hp, pDelta, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ0]
    nlinarith [Real.exp_pos 2]
  have hp0 : 0 < p := by linarith
  have hexpp : Real.exp (-p) = δ / Real.exp 2 := by
    rw [hp, pDelta, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  set rms := √((N : ℝ)⁻¹ * ∑ i, ε i ^ 2) with hrms
  have hrms0 : 0 ≤ rms := Real.sqrt_nonneg _
  set h : Fin N → (Fin N → 𝒵) → ℝ := fun i => cor6H P F i with hh
  set k : 𝒵 → ℝ := cor6K P F with hk
  set φ : (Fin N → 𝒵) → ℝ := fun S => ∑ i, h i S with hφ
  -- properties of the `h_i`
  have hm : ∀ i, Measurable (h i) := fun i => cor6H_meas (P := P) hF i
  have hbd : ∀ i, ∃ C, ∀ s, |h i s| ≤ C := fun i => ⟨2 * B, cor6H_abs (P := P) hF hB i⟩
  have hc1 : ∀ i, intOut P {i} (h i) =ᵐ[ν] 0 := fun i =>
    Eventually.of_forall fun s => cor6H_intOut_single (P := P) hF hB i s
  have hc2 : ∀ i, intOut P {i}ᶜ (h i) =ᵐ[ν] 0 := fun i =>
    Eventually.of_forall fun s => cor6H_intOut_compl (P := P) hF hB i s
  have hγ : ∀ i j : Fin N, 0 ≤ (fun (_ : Fin N) (j : Fin N) => 2 * ε j) i j := fun i j => by
    simp only; linarith [hε0 j]
  have hsens : ∀ i j, i ≠ j → ∀ s s' : Fin N → 𝒵, (∀ k, k ≠ j → s k = s' k) →
      |h i s - h i s'| ≤ (fun (_ : Fin N) (j : Fin N) => 2 * ε j) i j := fun i j hij s s' hss =>
    cor6H_sens (P := P) hF hB hstab i j hij s s' hss
  -- the gap decomposition
  have hgap : ∀ S : Fin N → 𝒵, |(∫ z, F S z ∂P) - (N : ℝ)⁻¹ * ∑ j, F S (S j)|
      ≤ 2 * rms + |φ S| / N + |(N : ℝ)⁻¹ * ∑ i, k (S i)| := by
    intro S
    have hD : ∀ i, |cor6Pop P F S - F S (S i) - cor6G P F i S| ≤ 2 * ε i := fun i =>
      cor6_D_bound (P := P) hF hB hstab i S
    have hdec : (∫ z, F S z ∂P) - (N : ℝ)⁻¹ * ∑ j, F S (S j)
        = (N : ℝ)⁻¹ * ∑ i, (cor6Pop P F S - F S (S i) - cor6G P F i S)
          + φ S / N + (N : ℝ)⁻¹ * ∑ i, k (S i) := by
      simp only [hφ, hh, hk, cor6H, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      unfold cor6Pop
      field_simp
      ring
    rw [hdec]
    have hsumD : |(N : ℝ)⁻¹ * ∑ i, (cor6Pop P F S - F S (S i) - cor6G P F i S)| ≤ 2 * rms := by
      rw [abs_mul, abs_inv, abs_of_pos hNpos]
      calc (N : ℝ)⁻¹ * |∑ i, (cor6Pop P F S - F S (S i) - cor6G P F i S)|
          ≤ (N : ℝ)⁻¹ * ∑ i, 2 * ε i :=
            mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hD i))
              (by positivity)
        _ = 2 * ((N : ℝ)⁻¹ * ∑ i, ε i) := by rw [← mul_sum]; ring
        _ ≤ 2 * rms := by linarith [mean_le_rms ε]
    have hφN : |φ S / N| = |φ S| / N := by rw [abs_div, abs_of_pos hNpos]
    calc |(N : ℝ)⁻¹ * ∑ i, (cor6Pop P F S - F S (S i) - cor6G P F i S) + φ S / N
          + (N : ℝ)⁻¹ * ∑ i, k (S i)|
        ≤ |(N : ℝ)⁻¹ * ∑ i, (cor6Pop P F S - F S (S i) - cor6G P F i S)| + |φ S / N|
          + |(N : ℝ)⁻¹ * ∑ i, k (S i)| := abs_add_three _ _ _
      _ ≤ 2 * rms + |φ S| / N + |(N : ℝ)⁻¹ * ∑ i, k (S i)| := by rw [hφN]; linarith
  -- the events
  set E1 : Set (Fin N → 𝒵) := {S | 83 * p * N * rms < |φ S|} with hE1d
  set E2 : Set (Fin N → 𝒵) := {S | B * √(p / N) + 2 * B * p / N < |(N : ℝ)⁻¹ * ∑ i, k (S i)|}
    with hE2d
  have hsub : {S : Fin N → 𝒵 | 84 * p * rms + B * √(p / N) + 2 * B * p / N
      < |(∫ z, F S z ∂P) - (N : ℝ)⁻¹ * ∑ j, F S (S j)|} ⊆ E1 ∪ E2 := by
    intro S hS
    by_contra hn
    simp only [Set.mem_union, hE1d, hE2d, Set.mem_setOf_eq, not_or, not_lt] at hn
    have hS' := hS
    simp only [Set.mem_setOf_eq] at hS'
    have h1 : |φ S| / N ≤ 83 * p * rms := by
      rw [div_le_iff₀ hNpos]; linarith [hn.1]
    have h2 : 2 * rms ≤ p * rms := mul_le_mul_of_nonneg_right hp2 hrms0
    have := hgap S
    linarith [hn.2]
  -- the dependent component
  have hE1 : ν.real E1 ≤ (Real.exp 2 - 2) * Real.exp (-p) := by
    have hRHS : 0 ≤ (Real.exp 2 - 2) * Real.exp (-p) := by
      have he := Real.add_one_le_exp 2
      have := Real.exp_pos (-p)
      nlinarith
    rcases hrms0.eq_or_lt with h0 | hpos
    · -- `ε = 0`: the dependent sum vanishes a.e.
      have hε : ∀ j, ε j = 0 := by
        have hs : (N : ℝ)⁻¹ * ∑ i, ε i ^ 2 ≤ 0 := by
          rw [hrms] at h0; exact Real.sqrt_eq_zero'.mp h0.symm
        have hs' : ∑ i, ε i ^ 2 = 0 := by
          have : 0 ≤ ∑ i, ε i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
          have : (N : ℝ)⁻¹ * ∑ i, ε i ^ 2 = 0 := le_antisymm hs (by positivity)
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h (inv_ne_zero hNpos.ne')
          · exact h
        intro j
        have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (ε i)).mp hs' j (mem_univ j)
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      have hfrob : frob (fun (_ : Fin N) (j : Fin N) => 2 * ε j) = 0 := by
        unfold frob; simp [hε]
      have hmom := stability_moment P h _ hm hbd hc1 hc2 hγ hsens (le_refl (3 : ℝ))
      rw [hfrob, mul_zero, Real.zero_rpow (by norm_num)] at hmom
      have hint : Integrable (fun s => |∑ i, h i s| ^ (3 : ℝ)) ν := by
        choose C hC using hbd
        refine Integrable.of_bound (C := (∑ i, C i) ^ (3 : ℝ))
          ((continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => hm i)).pow_const
            _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _)
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hC i s)) (by norm_num)
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun s => Real.rpow_nonneg (abs_nonneg (∑ i, h i s)) (3 : ℝ)) hint).mp
        (le_antisymm hmom (integral_nonneg fun s => Real.rpow_nonneg (abs_nonneg _) _))
      have hnull : ν E1 = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae] with s hs
        simp only [hE1d, Set.mem_setOf_eq, ← h0, mul_zero, not_lt]
        have : |∑ i, h i s| ^ (3 : ℝ) = 0 := hs
        rw [Real.rpow_eq_zero (abs_nonneg _) (by norm_num)] at this
        simp [hφ, this]
      rw [Measure.real, hnull, ENNReal.toReal_zero]
      exact hRHS
    · set a := 83 * p * N * rms with ha
      have ha0 : 0 < a := by positivity
      set r := max p 3 with hr
      have hr3 : 3 ≤ r := le_max_right _ _
      have htail := stability_tail P h _ hm hbd hc1 hc2 hγ hsens hr3 ha0
      have hfrob := frob_le_rms ε
      have hsub1 : E1 ⊆ {s | a ≤ |∑ i, h i s|} := fun s hs =>
        show a ≤ |∑ i, h i s| from le_of_lt hs
      calc ν.real E1 ≤ ν.real {s | a ≤ |∑ i, h i s|} := measureReal_mono hsub1
        _ ≤ (15 * r * frob (fun (_ : Fin N) (j : Fin N) => 2 * ε j) / a) ^ r := htail
        _ ≤ (15 * r * (2 * N * rms) / a) ^ r := by
            have hf0 := frob_nonneg (fun (_ : Fin N) (j : Fin N) => 2 * ε j)
            apply Real.rpow_le_rpow (by positivity) _ (by linarith)
            apply div_le_div_of_nonneg_right _ ha0.le
            exact mul_le_mul_of_nonneg_left hfrob (by positivity)
        _ = (30 * max p 3 / (83 * p)) ^ (max p 3) := by
            rw [ha, hr]; congr 1; field_simp; ring
        _ ≤ (Real.exp 2 - 2) * Real.exp (-p) := cor6_numeric hp2
  -- the independent component (Bernstein)
  have hE2 : ν.real E2 ≤ 2 * Real.exp (-p) := by
    have hbern := bernstein_two_sided P N (k := k) (cor6K_meas (P := P) hF) hB0
      (cor6K_abs (P := P) hF hB) (cor6K_mean (P := P) hF hB) (cor6K_var (P := P) hF hB)
      (by linarith : (0 : ℝ) ≤ B / 2) hp0.le
    refine (measureReal_mono ?_).trans hbern
    intro S hS
    simp only [hE2d, Set.mem_setOf_eq] at hS ⊢
    have hsq : √((N : ℝ) * p) = N * √(p / N) := by
      rw [show (N : ℝ) * p = N ^ 2 * (p / N) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le]
    rw [abs_mul, abs_inv, abs_of_pos hNpos] at hS
    rw [hsq]
    have := (lt_div_iff₀' hNpos).mp (by rwa [inv_mul_eq_div] at hS)
    have e : (N : ℝ) * (B * √(p / N) + 2 * B * p / N) = 2 * (B / 2) * (N * √(p / N)) + 2 * B * p := by
      field_simp
    linarith
  -- assemble
  calc ν.real {S : Fin N → 𝒵 | 84 * p * rms + B * √(p / N) + 2 * B * p / N
        < |(∫ z, F S z ∂P) - (N : ℝ)⁻¹ * ∑ j, F S (S j)|}
      ≤ ν.real (E1 ∪ E2) := measureReal_mono hsub
    _ ≤ ν.real E1 + ν.real E2 := measureReal_union_le _ _
    _ ≤ (Real.exp 2 - 2) * Real.exp (-p) + 2 * Real.exp (-p) := add_le_add hE1 hE2
    _ = δ := by rw [hexpp]; field_simp; ring

/-! ### `thm:independent_exposure_bound`, high-probability clauses (unconditional) -/

open scoped RealInnerProductSpace in
/-- `eq:exposure_joint_bound` of `thm:independent_exposure_bound`, unconditionally: step (a) is
`stabilityConcentration_holds`. Setting and hypotheses exactly as in
`exposure_joint_bound_of_concentration`. -/
theorem exposure_joint_bound [NeZero N] {n : ℕ} {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (out : Θ → (Fin N → 𝒵) → E) (hout : Measurable (Function.uncurry out))
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable (Function.uncurry ℓ)) {K : Set E}
    (hK : ∀ θ S, out θ S ∈ K) {A B : ℝ} (hA : 0 ≤ A)
    (hℓB : ∀ z, ∀ w ∈ K, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ v ∈ K, |ℓ w z - ℓ v z| ≤ A * ‖w - v‖)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) (J : Θ → Fin n → Fin N) (hJm : Measurable J)
    (hJ : Q.map J = unifPi n N)
    (hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ exposureVec a (J θ) i)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (out p.1 p.2) - empRisk ℓ p.2 (out p.1 p.2)|
        ≤ 84 * A * pDelta δ * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} :=
  exposure_joint_bound_of_concentration Q P (stabilityConcentration_holds P) out hout ℓ hℓm hK hA
    hℓB hLip a ha J hJm hJ hstab hδ0 hδ1 hη0 hη1

open scoped RealInnerProductSpace in
/-- `eq:explicit_minibatch_generalization` and `eq:explicit_minibatch_rate` of
`thm:independent_exposure_bound`, unconditionally (projected minibatch SGD with independent
uniform sampling with replacement). Setting and hypotheses exactly as in
`explicit_minibatch_rate_of_concentration`. -/
theorem explicit_minibatch_rate [NeZero N] {Θ : Type*} [MeasurableSpace Θ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} {b : ℕ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ)
    (hunif : Q.map (fun θ => batchOrder (T := T) (sched θ)) = unifPi (T * b) N)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 168 * A * α * G * pDelta δ
            * √((∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) ^ 2 / N ^ 2
              + cEta N η ^ 2 * (∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k ^ 2) / (N * b))
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} ∧
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 336 * A * G * pDelta δ / lam
            * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * (1 + √(Real.log (1 / η))) ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} :=
  explicit_minibatch_rate_of_concentration Q P (stabilityConcentration_holds P) hne hcl hcv grad
    hgradm hb hlam hlamL hα hαL hβ0 hβ1 hG hLipg hmono w₀ hw₀m hw₀ sched hsched ℓ hℓm hℓB hA hLip
    T hunif hδ0 hδ1 hη0 hη1

end

end EMA
