/-
Theorem 1 of `nguyencung2026algorithmic` (real-valued case, `p ≥ 3`):
for bounded measurable `h_i : 𝒵^N → ℝ` with `E[h_i | S_{-i}] = 0`, `E[h_i | Z_i] = 0` and
`|h_i(s) - h_i(s')| ≤ γ_{ij}` whenever `s, s'` differ only in coordinate `j ≠ i`,

  `E|∑_i h_i(S)|^p ≤ (15 p ‖Ω‖_F)^p`,   `‖Ω‖_F = (∑_{i ≠ j} γ_{ij}²)^{1/2}`,

and the Markov tail `P{|∑_i h_i(S)| ≥ a} ≤ (15 p ‖Ω‖_F / a)^p`.

Proof as in the reference: `L^p`–`L^q` duality with the test function
`f = sign(φ) |φ|^{p-1}`, `q = p/(p-1)`, the reconstruction (4.12), Lemma 7 and (4.8); then
`(15p/2 + 9p/(p-2))^{p-1} ≤ (15p/2)^p` for `p ≥ 3` (via `1 + x ≤ eˣ` and `e^{12/5} < 15p/2`).
-/
import External.NguyenCung2026.StabilityInterpolation

namespace EMA

open MeasureTheory Finset Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal

noncomputable section

lemma abs_mul_rpow_sub_one (x : ℝ) {r : ℝ} (hr : 1 < r) : |x| * |x| ^ (r - 1) = |x| ^ r := by
  by_cases hx : x = 0
  · subst hx; simp [Real.zero_rpow (by linarith : r ≠ 0), Real.zero_rpow (by linarith : r - 1 ≠ 0)]
  · rw [Real.rpow_sub_one (abs_pos.mpr hx).ne']
    field_simp

/-- `(15p/2 + 9p/(p-2))^{p-1} ≤ (15p/2)^p` for `p ≥ 3`. -/
lemma moment_constant_le {r : ℝ} (hr : 3 ≤ r) :
    (15 * r / 2 + 9 * r / (r - 2)) ^ (r - 1) ≤ (15 * r / 2) ^ r := by
  have hr2 : 0 < r - 2 := by linarith
  set a := 15 * r / 2 with ha
  set b := 1 + 6 / (5 * (r - 2)) with hb
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hab : 15 * r / 2 + 9 * r / (r - 2) = a * b := by
    rw [ha, hb]; field_simp; ring
  have hbexp : b ^ (r - 1) ≤ Real.exp 3 := by
    have h1 : b ≤ Real.exp (6 / (5 * (r - 2))) := by
      rw [hb, add_comm]; exact Real.add_one_le_exp _
    calc b ^ (r - 1) ≤ (Real.exp (6 / (5 * (r - 2)))) ^ (r - 1) :=
          Real.rpow_le_rpow hb0.le h1 (by linarith)
      _ = Real.exp (6 / (5 * (r - 2)) * (r - 1)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp 3 := by
          apply Real.exp_le_exp.mpr
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  have hexp3 : Real.exp 3 ≤ a := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this, ha]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [pow_le_pow_left₀ h0.le he.le 3]
  rw [hab, Real.mul_rpow ha0.le hb0.le]
  calc a ^ (r - 1) * b ^ (r - 1) ≤ a ^ (r - 1) * a :=
        mul_le_mul_of_nonneg_left (hbexp.trans hexp3) (Real.rpow_nonneg ha0.le _)
    _ = a ^ r := by
        rw [← Real.rpow_add_one ha0.ne']; ring_nf

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}
variable (P : Measure 𝒵) [IsProbabilityMeasure P]

/-- **Theorem 1** (moment form, `p ≥ 3`). -/
theorem stability_moment (h : Fin N → (Fin N → 𝒵) → ℝ) (γ : Fin N → Fin N → ℝ)
    (hm : ∀ i, Measurable (h i)) (hb : ∀ i, ∃ C, ∀ s, |h i s| ≤ C)
    (hc1 : ∀ i, intOut P {i} (h i) =ᵐ[dataLaw P N] 0)
    (hc2 : ∀ i, intOut P {i}ᶜ (h i) =ᵐ[dataLaw P N] 0)
    (hγ : ∀ i j, 0 ≤ γ i j)
    (hsens : ∀ i j, i ≠ j → ∀ s s' : Fin N → 𝒵, (∀ k, k ≠ j → s k = s' k) →
      |h i s - h i s'| ≤ γ i j)
    {r : ℝ} (hr : 3 ≤ r) :
    ∫ s, |∑ i, h i s| ^ r ∂(dataLaw P N) ≤ (15 * r * frob γ) ^ r := by
  set ν := dataLaw P N
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  set φ : (Fin N → 𝒵) → ℝ := fun s => ∑ i, h i s with hφ
  choose C hC using hb
  have hφm : Measurable φ := Finset.measurable_sum _ fun i _ => hm i
  have hφb : ∀ s, |φ s| ≤ ∑ i, C i := fun s =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hC i s)
  have hhm : ∀ i, MemLp (h i) 2 ν := fun i =>
    MemLp.of_bound (hm i).aestronglyMeasurable (C i)
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hC i s)
  -- the test function
  set f : (Fin N → 𝒵) → ℝ := fun s => |φ s| ^ (r - 1) * (if 0 ≤ φ s then 1 else -1) with hf
  have hfm : Measurable f :=
    ((continuous_abs.measurable.comp hφm).pow_const _).mul
      (Measurable.ite (measurableSet_le measurable_const hφm) measurable_const measurable_const)
  have habsf : ∀ s, |f s| = |φ s| ^ (r - 1) := by
    intro s
    simp only [hf, abs_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    split_ifs <;> simp
  have hfb : ∀ s, |f s| ≤ (∑ i, C i) ^ (r - 1) := fun s => by
    rw [habsf]; exact Real.rpow_le_rpow (abs_nonneg _) (hφb s) (by linarith)
  have hfL : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable _
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hfb s)
  have hφf : ∀ s, φ s * f s = |φ s| ^ r := by
    intro s
    simp only [hf]
    rw [← abs_mul_rpow_sub_one (φ s) hr1]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (not_le.mp h0)]; ring
  set q := r / (r - 1) with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div (by linarith)]; linarith
  have hq2 : q < 2 := by rw [hq, div_lt_iff₀ (by linarith)]; linarith
  have hfq : ∀ s, |f s| ^ q = |φ s| ^ r := by
    intro s
    rw [habsf, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; rw [hq]; field_simp
  -- the key inequality
  set M := ∫ s, |φ s| ^ r ∂ν with hM
  have hM0 : 0 ≤ M := integral_nonneg fun s => Real.rpow_nonneg (abs_nonneg _) _
  have hKI := abs_integral_sum_mul_le P h γ hhm hc1 hc2 hγ hsens hfL
  have h48 := sum_gamma_integral_rieszOp_le P hγ hfL hfm hq1 hq2
  have hMle : M ≤ 2 * frob γ * (interpConst q * M) ^ (1 / q) := by
    have e1 : ∫ s, (∑ i, h i s) * f s ∂ν = M := by
      rw [hM]; exact integral_congr_ae (Eventually.of_forall fun s => hφf s)
    have e2 : ∫ s, |f s| ^ q ∂ν = M := by
      rw [hM]; exact integral_congr_ae (Eventually.of_forall fun s => hfq s)
    rw [e1, abs_of_nonneg hM0] at hKI
    rw [e2] at h48
    linarith
  -- solve for `M`
  have hA := interpConst_nonneg hq1 hq2
  have hAq : interpConst q = 15 * r / 2 + 9 * r / (r - 2) := by
    have h1 : r - 1 ≠ 0 := by linarith
    have h2 : r - 2 ≠ 0 := by linarith
    have e1 : 15 * q / (2 * (q - 1)) = 15 * r / 2 := by
      rw [hq, div_sub_one h1]
      field_simp
      ring
    have e2 : 9 * q / (2 - q) = 9 * r / (r - 2) := by
      have : 2 - r / (r - 1) = (r - 2) / (r - 1) := by field_simp; ring
      rw [hq, this]
      field_simp
    unfold interpConst
    rw [e1, e2]
  rcases hM0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact Real.rpow_nonneg (by have := frob_nonneg γ; positivity) _
  have hinvq : 1 / q = (r - 1) / r := by rw [hq]; field_simp
  have hsplit : M = M ^ (1 / q) * M ^ (1 / r) := by
    rw [← Real.rpow_add hpos, hinvq]
    rw [show (r - 1) / r + 1 / r = 1 by field_simp; ring, Real.rpow_one]
  have hMq : 0 < M ^ (1 / q) := Real.rpow_pos_of_pos hpos _
  have hroot : M ^ (1 / r) ≤ 2 * frob γ * interpConst q ^ (1 / q) := by
    rw [Real.mul_rpow hA hM0] at hMle
    have : M ^ (1 / q) * M ^ (1 / r) ≤ M ^ (1 / q) * (2 * frob γ * interpConst q ^ (1 / q)) := by
      rw [← hsplit]; linarith
    exact le_of_mul_le_mul_left this hMq
  have hR0 : 0 ≤ 2 * frob γ * interpConst q ^ (1 / q) := by
    have := frob_nonneg γ; have := Real.rpow_nonneg hA (1 / q); positivity
  calc M = (M ^ (1 / r)) ^ r := by rw [← Real.rpow_mul hM0, one_div_mul_cancel hr0.ne',
        Real.rpow_one]
    _ ≤ (2 * frob γ * interpConst q ^ (1 / q)) ^ r :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hroot hr0.le
    _ = (2 * frob γ) ^ r * interpConst q ^ (r - 1) := by
        rw [Real.mul_rpow (by have := frob_nonneg γ; positivity) (Real.rpow_nonneg hA _),
          ← Real.rpow_mul hA, hinvq]
        congr 2; field_simp
    _ ≤ (2 * frob γ) ^ r * (15 * r / 2) ^ r := by
        rw [hAq]
        exact mul_le_mul_of_nonneg_left (moment_constant_le hr)
          (Real.rpow_nonneg (by have := frob_nonneg γ; positivity) _)
    _ = (15 * r * frob γ) ^ r := by
        rw [← Real.mul_rpow (by have := frob_nonneg γ; positivity) (by positivity)]
        congr 1; ring

/-- **Theorem 1** (Markov tail): `P{|∑_i h_i| ≥ a} ≤ (15 p ‖Ω‖_F / a)^p` for `p ≥ 3`. -/
theorem stability_tail (h : Fin N → (Fin N → 𝒵) → ℝ) (γ : Fin N → Fin N → ℝ)
    (hm : ∀ i, Measurable (h i)) (hb : ∀ i, ∃ C, ∀ s, |h i s| ≤ C)
    (hc1 : ∀ i, intOut P {i} (h i) =ᵐ[dataLaw P N] 0)
    (hc2 : ∀ i, intOut P {i}ᶜ (h i) =ᵐ[dataLaw P N] 0)
    (hγ : ∀ i j, 0 ≤ γ i j)
    (hsens : ∀ i j, i ≠ j → ∀ s s' : Fin N → 𝒵, (∀ k, k ≠ j → s k = s' k) →
      |h i s - h i s'| ≤ γ i j)
    {r : ℝ} (hr : 3 ≤ r) {a : ℝ} (ha : 0 < a) :
    (dataLaw P N).real {s | a ≤ |∑ i, h i s|} ≤ (15 * r * frob γ / a) ^ r := by
  set ν := dataLaw P N
  have hr0 : 0 < r := by linarith
  have hmom := stability_moment P h γ hm hb hc1 hc2 hγ hsens hr
  choose C hC using hb
  have hφm : Measurable fun s => ∑ i, h i s := Finset.measurable_sum _ fun i _ => hm i
  have hint : Integrable (fun s => |∑ i, h i s| ^ r) ν := by
    refine Integrable.of_bound (C := (∑ i, C i) ^ r)
      ((continuous_abs.measurable.comp hφm).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hC i s)) hr0.le
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun s => Real.rpow_nonneg (abs_nonneg (∑ i, h i s)) r) hint (a ^ r)
  have hsub : {s | a ≤ |∑ i, h i s|} ⊆ {s | a ^ r ≤ |∑ i, h i s| ^ r} := fun s hs =>
    Real.rpow_le_rpow ha.le hs hr0.le
  have har : 0 < a ^ r := Real.rpow_pos_of_pos ha r
  rw [Real.div_rpow (by have := frob_nonneg γ; positivity) ha.le, le_div_iff₀ har]
  calc ν.real {s | a ≤ |∑ i, h i s|} * a ^ r ≤ ν.real {s | a ^ r ≤ |∑ i, h i s| ^ r} * a ^ r :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) har.le
    _ ≤ ∫ s, |∑ i, h i s| ^ r ∂ν := by linarith
    _ ≤ (15 * r * frob γ) ^ r := hmom

end

end EMA
