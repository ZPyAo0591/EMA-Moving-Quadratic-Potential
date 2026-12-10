/-
A Bernstein-type inequality for sums of i.i.d. bounded centred coordinates on `P^N`
(the independent component in the proof of Corollary 6 of `nguyencung2026algorithmic`;
cf. Lemma 2 there, real-valued case):

if `|k| ≤ M`, `E k(Z) = 0` and `E k(Z)² ≤ σ²`, then for every `t ≥ 0`

  `P^N{ |∑_i k(Z_i)| > 2σ √(N t) + 2 M t } ≤ 2 e^{-t}`.

Proof: Chernoff with `E e^{λ k} ≤ 1 + λ² σ² ≤ e^{λ² σ²}` for `0 ≤ λ M ≤ 1`
(`e^x ≤ 1 + x + x²` for `|x| ≤ 1`), independence of the coordinates under `P^N`
(`integral_fintype_prod_eq_prod`) and the choice `λ = min{1/M, √t/(σ√N)}`.
-/
import EMA.Auxiliary.Hoeffding

namespace EMA

open MeasureTheory Finset Filter

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Measure 𝒵) [IsProbabilityMeasure P]

/-- `E e^{λ k} ≤ e^{λ² σ²}` for `0 ≤ λ`, `λ M ≤ 1`. -/
lemma integral_exp_le {k : 𝒵 → ℝ} (hk : Measurable k) {M σ : ℝ} (hkM : ∀ z, |k z| ≤ M)
    (hmean : ∫ z, k z ∂P = 0) (hvar : ∫ z, k z ^ 2 ∂P ≤ σ ^ 2) {l : ℝ} (hl : 0 ≤ l)
    (hlM : l * M ≤ 1) :
    ∫ z, Real.exp (l * k z) ∂P ≤ Real.exp (l ^ 2 * σ ^ 2) := by
  have hki : Integrable k P :=
    Integrable.of_bound hk.aestronglyMeasurable M (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hkM z)
  have hk2i : Integrable (fun z => k z ^ 2) P :=
    Integrable.of_bound (hk.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hkM z) 2)
  have hei : Integrable (fun z => Real.exp (l * k z)) P :=
    Integrable.of_bound (Real.measurable_exp.comp (hk.const_mul l)).aestronglyMeasurable
      (Real.exp (l * M)) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hkM z)) hl))
  have hpt : ∀ z, Real.exp (l * k z) ≤ 1 + l * k z + l ^ 2 * k z ^ 2 := by
    intro z
    have hx : |l * k z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hl]
      exact (mul_le_mul_of_nonneg_left (hkM z) hl).trans hlM
    have := Real.abs_exp_sub_one_sub_id_le hx
    have := (abs_le.mp this).2
    nlinarith
  have i1 : Integrable (fun z => 1 + l * k z) P := (integrable_const 1).add (hki.const_mul l)
  have i2 : Integrable (fun z => l ^ 2 * k z ^ 2) P := hk2i.const_mul _
  calc ∫ z, Real.exp (l * k z) ∂P ≤ ∫ z, (1 + l * k z + l ^ 2 * k z ^ 2) ∂P :=
        integral_mono hei (i1.add i2) hpt
    _ = 1 + l ^ 2 * ∫ z, k z ^ 2 ∂P := by
        rw [integral_add i1 i2, integral_add (integrable_const 1) (hki.const_mul l),
          integral_const_mul, integral_const_mul, hmean]
        simp
    _ ≤ 1 + l ^ 2 * σ ^ 2 := by gcongr
    _ ≤ Real.exp (l ^ 2 * σ ^ 2) := by linarith [Real.add_one_le_exp (l ^ 2 * σ ^ 2)]

/-- Chernoff bound for `∑_i k(Z_i)` under `P^N`. -/
lemma chernoff_sum (N : ℕ) {k : 𝒵 → ℝ} (hk : Measurable k) {M σ : ℝ} (hkM : ∀ z, |k z| ≤ M)
    (hmean : ∫ z, k z ∂P = 0) (hvar : ∫ z, k z ^ 2 ∂P ≤ σ ^ 2) {l : ℝ} (hl : 0 ≤ l)
    (hlM : l * M ≤ 1) (a : ℝ) :
    (dataLaw P N).real {S | a ≤ ∑ i, k (S i)}
      ≤ Real.exp (-(l * a) + N * (l ^ 2 * σ ^ 2)) := by
  set ν := dataLaw P N
  have hsm : Measurable fun S : Fin N → 𝒵 => ∑ i, k (S i) :=
    Finset.measurable_sum _ fun i _ => hk.comp (measurable_pi_apply i)
  have hprod : ∫ S, Real.exp (l * ∑ i, k (S i)) ∂ν = (∫ z, Real.exp (l * k z) ∂P) ^ N := by
    have e : (fun S : Fin N → 𝒵 => Real.exp (l * ∑ i, k (S i)))
        = fun S => ∏ i, Real.exp (l * k (S i)) := by
      funext S; rw [mul_sum, Real.exp_sum]
    rw [e, integral_fintype_prod_eq_prod (fun _ y => Real.exp (l * k y)), prod_const, card_univ,
      Fintype.card_fin]
  have hexp_i : Integrable (fun S : Fin N → 𝒵 => Real.exp (l * ∑ i, k (S i))) ν := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hsm.const_mul l)).aestronglyMeasurable
      (Real.exp (l * (N * M))) (Eventually.of_forall fun S => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hl)
    calc ∑ i, k (S i) ≤ ∑ _i : Fin N, M := sum_le_sum fun i _ => (le_abs_self _).trans (hkM _)
      _ = N * M := by simp
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun S => (Real.exp_pos (l * ∑ i, k (S i))).le) hexp_i (Real.exp (l * a))
  have hsub : {S : Fin N → 𝒵 | a ≤ ∑ i, k (S i)}
      ⊆ {S | Real.exp (l * a) ≤ Real.exp (l * ∑ i, k (S i))} := fun S hS =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hl)
  have hmgf := integral_exp_le P hk hkM hmean hvar hl hlM
  have hpow : (∫ z, Real.exp (l * k z) ∂P) ^ N ≤ Real.exp (N * (l ^ 2 * σ ^ 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun z => (Real.exp_pos _).le) hmgf N
  have hpos : 0 < Real.exp (l * a) := Real.exp_pos _
  rw [Real.exp_add, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hpos]
  calc ν.real {S | a ≤ ∑ i, k (S i)} * Real.exp (l * a)
      ≤ ν.real {S | Real.exp (l * a) ≤ Real.exp (l * ∑ i, k (S i))} * Real.exp (l * a) :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) hpos.le
    _ ≤ ∫ S, Real.exp (l * ∑ i, k (S i)) ∂ν := by linarith
    _ ≤ Real.exp (N * (l ^ 2 * σ ^ 2)) := by rw [hprod]; exact hpow

/-- One-sided Bernstein bound. -/
lemma bernstein_one_sided (N : ℕ) {k : 𝒵 → ℝ} (hk : Measurable k) {M σ : ℝ} (hM : 0 < M)
    (hkM : ∀ z, |k z| ≤ M) (hmean : ∫ z, k z ∂P = 0) (hvar : ∫ z, k z ^ 2 ∂P ≤ σ ^ 2)
    (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 < t) :
    (dataLaw P N).real {S | 2 * σ * √(N * t) + 2 * M * t ≤ ∑ i, k (S i)} ≤ Real.exp (-t) := by
  set a := 2 * σ * √(N * t) + 2 * M * t with ha
  have hst : √(N * t) = √N * √t := Real.sqrt_mul (Nat.cast_nonneg N) t
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsN := Real.sq_sqrt hN0
  have hst2 := Real.sq_sqrt ht.le
  have hsqN : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hsqt : 0 < √t := Real.sqrt_pos.mpr ht
  by_cases hcase : M * √t ≤ σ * √(N : ℝ)
  · -- λ = √t / (σ √N)
    have hσN : 0 < σ * √(N : ℝ) := lt_of_lt_of_le (by positivity) hcase
    have hσ0 : 0 < σ := by
      rcases hσ.eq_or_lt with h | h
      · rw [← h, zero_mul] at hσN; exact absurd hσN (lt_irrefl 0)
      · exact h
    have hsN0 : 0 < √(N : ℝ) := by
      rcases hsqN.eq_or_lt with h | h
      · rw [← h, mul_zero] at hσN; exact absurd hσN (lt_irrefl 0)
      · exact h
    have hNpos : (0 : ℝ) < N := by rw [← hsN]; positivity
    set l := √t / (σ * √(N : ℝ)) with hl
    have hl0 : 0 ≤ l := by positivity
    have hlM : l * M ≤ 1 := by
      have h1 : √t * M ≤ σ * √(N : ℝ) := by linarith [mul_comm M √t]
      calc l * M = (√t * M) / (σ * √(N : ℝ)) := by rw [hl]; ring
        _ ≤ 1 := (div_le_one hσN).mpr h1
    refine (chernoff_sum P N hk hkM hmean hvar hl0 hlM a).trans (Real.exp_le_exp.mpr ?_)
    have e1 : l * (2 * σ * √(N * t)) = 2 * t := by
      rw [hl, hst, div_mul_eq_mul_div, div_eq_iff hσN.ne']
      linear_combination (2 * σ * √(N : ℝ)) * hst2
    have hl2 : l ^ 2 = t / (σ ^ 2 * N) := by
      rw [hl, div_pow, mul_pow, hst2, hsN]
    have e2 : (N : ℝ) * (l ^ 2 * σ ^ 2) = t := by
      rw [hl2]; field_simp
    have e3 : 0 ≤ l * (2 * M * t) := by positivity
    rw [ha, mul_add, e1, e2]; linarith
  · -- λ = 1/M
    push_neg at hcase
    set l := 1 / M with hl
    have hl0 : 0 ≤ l := by positivity
    have hlM : l * M ≤ 1 := le_of_eq (by rw [hl, one_div_mul_cancel hM.ne'])
    refine (chernoff_sum P N hk hkM hmean hvar hl0 hlM a).trans (Real.exp_le_exp.mpr ?_)
    have h1 : (N : ℝ) * σ ^ 2 ≤ M ^ 2 * t := by
      have h := mul_self_le_mul_self (by positivity) hcase.le
      calc (N : ℝ) * σ ^ 2 = (σ * √(N : ℝ)) * (σ * √(N : ℝ)) := by
            linear_combination (-σ ^ 2) * hsN
        _ ≤ (M * √t) * (M * √t) := h
        _ = M ^ 2 * t := by linear_combination M ^ 2 * hst2
    have e1 : l * (2 * M * t) = 2 * t := by
      rw [hl]; field_simp
    have e2 : (N : ℝ) * (l ^ 2 * σ ^ 2) ≤ t := by
      have : (N : ℝ) * (l ^ 2 * σ ^ 2) = (N * σ ^ 2) / M ^ 2 := by rw [hl]; field_simp
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    have e3 : 0 ≤ l * (2 * σ * √(N * t)) := by positivity
    rw [ha, mul_add, e1]; linarith

/-- **Bernstein inequality** (two-sided):
`P^N{|∑_i k(Z_i)| > 2σ√(Nt) + 2Mt} ≤ 2 e^{-t}`. -/
theorem bernstein_two_sided (N : ℕ) {k : 𝒵 → ℝ} (hk : Measurable k) {M σ : ℝ} (hM : 0 ≤ M)
    (hkM : ∀ z, |k z| ≤ M) (hmean : ∫ z, k z ∂P = 0) (hvar : ∫ z, k z ^ 2 ∂P ≤ σ ^ 2)
    (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    (dataLaw P N).real {S | 2 * σ * √(N * t) + 2 * M * t < |∑ i, k (S i)|}
      ≤ 2 * Real.exp (-t) := by
  set ν := dataLaw P N
  rcases ht.eq_or_lt with h0 | ht0
  · subst h0
    calc ν.real _ ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
      _ ≤ 2 * Real.exp (-0) := by simp
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hk0 : ∀ z, k z = 0 := fun z => abs_nonpos_iff.mp (hM0 ▸ hkM z)
    have : {S : Fin N → 𝒵 | 2 * σ * √(N * t) + 2 * M * t < |∑ i, k (S i)|} = ∅ := by
      ext S
      simp only [hk0, sum_const_zero, abs_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_lt]
      positivity
    rw [this]; simp; positivity
  set a := 2 * σ * √(N * t) + 2 * M * t
  have hsub : {S : Fin N → 𝒵 | a < |∑ i, k (S i)|}
      ⊆ {S | a ≤ ∑ i, k (S i)} ∪ {S | a ≤ ∑ i, (fun z => -k z) (S i)} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS
    rcases le_or_gt 0 (∑ i, k (S i)) with h | h
    · left; rw [abs_of_nonneg h] at hS; exact hS.le
    · right
      simp only [Set.mem_setOf_eq, sum_neg_distrib]
      rw [abs_of_neg h] at hS; exact hS.le
  have h1 := bernstein_one_sided P N hk hMpos hkM hmean hvar hσ ht0
  have h2 := bernstein_one_sided P N (k := fun z => -k z) hk.neg hMpos
    (fun z => by rw [abs_neg]; exact hkM z) (by rw [integral_neg, hmean, neg_zero])
    (by simpa using hvar) hσ ht0
  calc ν.real {S | a < |∑ i, k (S i)|}
      ≤ ν.real ({S | a ≤ ∑ i, k (S i)} ∪ {S | a ≤ ∑ i, (fun z => -k z) (S i)}) :=
        measureReal_mono hsub
    _ ≤ ν.real {S | a ≤ ∑ i, k (S i)} + ν.real {S | a ≤ ∑ i, (fun z => -k z) (S i)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add h1 h2
    _ = 2 * Real.exp (-t) := by ring

end

end EMA
