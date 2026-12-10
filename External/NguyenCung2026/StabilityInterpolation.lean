/-
Marcinkiewicz-type interpolation for `T_Ω` (Lemma 6 of `nguyencung2026algorithmic`) and the
weighted `L¹` estimate (4.8), real-valued case.

* `distF_split` : `P̂{|T_Ω f| > t} ≤ (15/(2t)) E[|f| 1{|f| > t}] + (9/t²) E[f² 1{|f| ≤ t}]`
  (split `f` at height `t`; Lemma 5 at `2t/3` and Lemma 3 at `t/3`);
* `lintegral_kern` : the one-dimensional integrals
  `∫₀^∞ (15/2) t^{q-2} |y| 1{t < |y|} + 9 t^{q-3} y² 1{|y| ≤ t} dt = (15/(2(q-1)) + 9/(2-q)) |y|^q`;
* `lintegral_tOp_rpow_le` : Lemma 6, `E_{P̂}|T_Ω f|^q ≤ A_q E|f|^q` with
  `A_q = 15q/(2(q-1)) + 9q/(2-q)` for `1 < q < 2`;
* `sum_gamma_integral_rieszOp_le` : eq. (4.8),
  `∑_{i ≠ j} γ_{ij} E|R_{ij} f| ≤ ‖Ω‖_F (A_q E|f|^q)^{1/q}`.
-/
import External.NguyenCung2026.StabilityWeakType

namespace EMA

open MeasureTheory Finset Filter Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

noncomputable section

/-- The interpolation constant `A_q = 15q/(2(q-1)) + 9q/(2-q)`. -/
def interpConst (q : ℝ) : ℝ := 15 * q / (2 * (q - 1)) + 9 * q / (2 - q)

/-- The kernel `(15/2) t^{q-2} |y| 1{t < |y|} + 9 t^{q-3} y² 1{|y| ≤ t}`. -/
def kern (q t y : ℝ) : ℝ :=
  15 / 2 * t ^ (q - 2) * (if t < |y| then |y| else 0) + 9 * t ^ (q - 3) * (if |y| ≤ t then y ^ 2 else 0)

lemma kern_nonneg {q t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 0 ≤ kern q t y := by
  unfold kern
  have h1 : 0 ≤ t ^ (q - 2) := Real.rpow_nonneg ht _
  have h2 : 0 ≤ t ^ (q - 3) := Real.rpow_nonneg ht _
  have h3 : 0 ≤ (if t < |y| then |y| else 0) := by split_ifs <;> simp
  have h4 : 0 ≤ (if |y| ≤ t then y ^ 2 else 0) := by split_ifs <;> positivity
  positivity

lemma measurable_kern (q : ℝ) : Measurable fun p : ℝ × ℝ => kern q p.1 p.2 := by
  have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < |p.2|} :=
    measurableSet_lt measurable_fst (continuous_abs.measurable.comp measurable_snd)
  have hle : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ p.1} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_fst
  have h1 : Measurable fun p : ℝ × ℝ => if p.1 < |p.2| then |p.2| else 0 :=
    Measurable.ite hlt (continuous_abs.measurable.comp measurable_snd) measurable_const
  have h2 : Measurable fun p : ℝ × ℝ => if |p.2| ≤ p.1 then p.2 ^ 2 else 0 :=
    Measurable.ite hle (measurable_snd.pow_const 2) measurable_const
  have h3 : Measurable fun p : ℝ × ℝ => p.1 ^ (q - 2) := measurable_fst.pow_const (q - 2)
  have h4 : Measurable fun p : ℝ × ℝ => p.1 ^ (q - 3) := measurable_fst.pow_const (q - 3)
  have h5 : Measurable fun p : ℝ × ℝ => (15 / 2 : ℝ) * p.1 ^ (q - 2) := measurable_const.mul h3
  have h6 : Measurable fun p : ℝ × ℝ => (9 : ℝ) * p.1 ^ (q - 3) := measurable_const.mul h4
  exact (h5.mul h1).add (h6.mul h2)

/-- `∫_{(0,Y)} t^{q-2} dt = Y^{q-1}/(q-1)` in `ℝ≥0∞`. -/
lemma lintegral_Ioo_rpow {q Y : ℝ} (hq : 1 < q) (hY : 0 ≤ Y) :
    ∫⁻ t in Ioo 0 Y, ENNReal.ofReal (t ^ (q - 2)) = ENNReal.ofReal (Y ^ (q - 1) / (q - 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (q - 2)) volume 0 Y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint' : IntegrableOn (fun t : ℝ => t ^ (q - 2)) (Ioo 0 Y) :=
    (hint.1).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint'
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht =>
      Real.rpow_nonneg ht.1.le _))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hY,
    integral_rpow (Or.inl (by linarith))]
  have : (q - 2 + 1) = q - 1 := by ring
  rw [this, Real.zero_rpow (by linarith), sub_zero]

/-- `∫_{(Y,∞)} t^{q-3} dt = Y^{q-2}/(2-q)` in `ℝ≥0∞`. -/
lemma lintegral_Ioi_rpow {q Y : ℝ} (hq : q < 2) (hY : 0 < Y) :
    ∫⁻ t in Ioi Y, ENNReal.ofReal (t ^ (q - 3)) = ENNReal.ofReal (Y ^ (q - 2) / (2 - q)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (q - 3)) (Ioi Y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hY
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
      Real.rpow_nonneg (hY.le.trans (le_of_lt ht)) _))]
  congr 1
  rw [integral_Ioi_rpow_of_lt (by linarith) hY]
  have : (q - 3 + 1) = q - 2 := by ring
  rw [this, neg_div, ← div_neg, neg_sub]

/-- The one-dimensional kernel integral. -/
theorem lintegral_kern {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (y : ℝ) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (kern q t y)
      = ENNReal.ofReal ((15 / (2 * (q - 1)) + 9 / (2 - q)) * |y| ^ q) := by
  by_cases hy : y = 0
  · subst hy
    have : ∀ t : ℝ, kern q t 0 = 9 * t ^ (q - 3) * (if (0 : ℝ) ≤ t then 0 else 0) := by
      intro t; simp [kern]
    simp [kern, Real.zero_rpow (by linarith : q ≠ 0)]
  have hY : 0 < |y| := abs_pos.mpr hy
  -- split the kernel
  have hsplit : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (kern q t y)
      = (Iio |y|).indicator (fun t => ENNReal.ofReal (15 / 2 * |y|) * ENNReal.ofReal (t ^ (q - 2))) t
        + (Ici |y|).indicator (fun t => ENNReal.ofReal (9 * y ^ 2) * ENNReal.ofReal (t ^ (q - 3))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    unfold kern
    by_cases h : t < |y|
    · have h' : ¬ |y| ≤ t := not_le.mpr h
      rw [if_pos h, if_neg h', indicator_of_mem (Set.mem_Iio.mpr h),
        indicator_of_notMem (fun hh => h' (Set.mem_Ici.mp hh)), add_zero, mul_zero, add_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have h' : |y| ≤ t := not_lt.mp h
      rw [if_neg h, if_pos h', indicator_of_notMem (fun hh => h (Set.mem_Iio.mp hh)),
        indicator_of_mem (Set.mem_Ici.mpr h'), zero_add, mul_zero, zero_add,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hsplit]
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (15 / 2 * |y|) * ENNReal.ofReal (t ^ (q - 2)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  rw [lintegral_add_left ((hm1.indicator measurableSet_Iio))]
  have hset : Ici |y| ∩ Ioi (0 : ℝ) = Ici |y| :=
    Set.inter_eq_left.mpr fun t ht => lt_of_lt_of_le hY ht
  rw [lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Ici,
    Iio_inter_Ioi, hset, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow hq1 hY.le,
    setLIntegral_congr Ioi_ae_eq_Ici.symm, lintegral_Ioi_rpow hq2 hY,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have e1 : |y| ^ (q - 1) = |y| ^ q / |y| := by
    rw [Real.rpow_sub hY, Real.rpow_one]
  have e2 : |y| ^ (q - 2) = |y| ^ q / |y| ^ 2 := by
    rw [Real.rpow_sub hY, Real.rpow_two]
  have hq1' : q - 1 ≠ 0 := by linarith
  have hq2' : 2 - q ≠ 0 := by linarith
  rw [e1, e2, ← sq_abs y]
  field_simp

lemma sum_erase_eq_sum_offDiag {M : Type*} [AddCommMonoid M] {N : ℕ} (F : Fin N → Fin N → M) :
    ∑ i, ∑ j ∈ univ.erase i, F i j
      = ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), F p.1 p.2 := by
  rw [sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_ne' univ i, sum_filter]
  exact sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h, eq_comm]

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}
variable (P : Measure 𝒵) [IsProbabilityMeasure P]

/-- Splitting `f` at height `t`. -/
theorem distF_split {γ : Fin N → Fin N → ℝ} (hω : 0 < frob γ) {f : (Fin N → 𝒵) → ℝ}
    (hf : MemLp f 2 (dataLaw P N)) (hfm : Measurable f) {t : ℝ} (ht : 0 < t) :
    distF P γ f t ≤ 15 / (2 * t) * ∫ s, (if t < |f s| then |f s| else 0) ∂(dataLaw P N)
      + 9 / t ^ 2 * ∫ s, (if |f s| ≤ t then f s ^ 2 else 0) ∂(dataLaw P N) := by
  set ν := dataLaw P N
  set ν2 := ν.prod ν
  set f1 : (Fin N → 𝒵) → ℝ := fun s => if t < |f s| then f s else 0 with hf1d
  set f2 : (Fin N → 𝒵) → ℝ := fun s => if t < |f s| then 0 else f s with hf2d
  have hS : MeasurableSet {s | t < |f s|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hfm)
  have hf1m : Measurable f1 := Measurable.ite hS hfm measurable_const
  have hf2m : Measurable f2 := Measurable.ite hS measurable_const hfm
  have hf1 : MemLp f1 2 ν := MemLp.of_le hf hf1m.aestronglyMeasurable
    (Eventually.of_forall fun s => by simp only [hf1d]; split_ifs <;> simp)
  have hf2 : MemLp f2 2 ν := MemLp.of_le hf hf2m.aestronglyMeasurable
    (Eventually.of_forall fun s => by simp only [hf2d]; split_ifs <;> simp)
  have hsum : f = fun s => f1 s + f2 s := by
    funext s; simp only [hf1d, hf2d]; split_ifs <;> simp
  have hpair : ∀ i j, ν2.real {x | t < |tOp P γ i j f x|}
      ≤ ν2.real {x | 2 * t / 3 < |tOp P γ i j f1 x|} + ν2.real {x | t / 3 < |tOp P γ i j f2 x|} := by
    intro i j
    have hae := rieszOp_add_ae P hf1 hf2 i j
    rw [← hsum] at hae
    have hsub : {x | t < |tOp P γ i j f x|} ≤ᵐ[ν2]
        ({x | 2 * t / 3 < |tOp P γ i j f1 x|} ∪ {x | t / 3 < |tOp P γ i j f2 x|} : Set _) := by
      filter_upwards [hae] with x hx
      intro hxt
      have htx : tOp P γ i j f x = tOp P γ i j f1 x + tOp P γ i j f2 x := by
        simp only [tOp]; rw [hx]; ring
      have hxt' : t < |tOp P γ i j f x| := hxt
      rw [htx] at hxt'
      rcases le_or_gt |tOp P γ i j f1 x| (2 * t / 3) with h1 | h1
      · right
        show t / 3 < |tOp P γ i j f2 x|
        by_contra h2
        push_neg at h2
        have := abs_add_le (tOp P γ i j f1 x) (tOp P γ i j f2 x)
        linarith
      · exact Or.inl h1
    calc ν2.real {x | t < |tOp P γ i j f x|}
        ≤ ν2.real ({x | 2 * t / 3 < |tOp P γ i j f1 x|} ∪ {x | t / 3 < |tOp P γ i j f2 x|}) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ _ := measureReal_union_le _ _
  have h1 := distF_weak P hω hf1 (by positivity : (0 : ℝ) < 2 * t / 3)
  have h2 := distF_le_sq P hω hf2 (by positivity : (0 : ℝ) < t / 3)
  have e1 : ∫ s, |f1 s| ∂ν = ∫ s, (if t < |f s| then |f s| else 0) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun s => by simp only [hf1d]; split_ifs <;> simp)
  have e2 : ∫ s, f2 s ^ 2 ∂ν = ∫ s, (if |f s| ≤ t then f s ^ 2 else 0) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun s => by
      simp only [hf2d]
      by_cases h : t < |f s|
      · rw [if_pos h, if_neg (not_le.mpr h)]; simp
      · rw [if_neg h, if_pos (not_lt.mp h)])
  rw [e1] at h1
  rw [e2] at h2
  calc distF P γ f t ≤ distF P γ f1 (2 * t / 3) + distF P γ f2 (t / 3) := by
        simp only [distF, ← sum_add_distrib]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair i j) (wθ_nonneg γ i j)
    _ ≤ 5 * (∫ s, (if t < |f s| then |f s| else 0) ∂ν) / (2 * t / 3)
        + (∫ s, (if |f s| ≤ t then f s ^ 2 else 0) ∂ν) / (t / 3) ^ 2 := add_le_add h1 h2
    _ = _ := by field_simp; ring

/-- **Lemma 6** (interpolation): `E_{P̂}|T_Ω f|^q ≤ A_q E|f|^q` for `1 < q < 2`. -/
theorem lintegral_tOp_rpow_le {γ : Fin N → Fin N → ℝ} (hω : 0 < frob γ)
    {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N)) (hfm : Measurable f)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∑ i, ∑ j ∈ univ.erase i, ENNReal.ofReal (wθ γ i j) *
        ∫⁻ x, ENNReal.ofReal (|tOp P γ i j f x| ^ q) ∂((dataLaw P N).prod (dataLaw P N))
      ≤ ENNReal.ofReal (interpConst q) * ∫⁻ s, ENNReal.ofReal (|f s| ^ q) ∂(dataLaw P N) := by
  set ν := dataLaw P N
  set ν2 := ν.prod ν
  have hq0 : 0 < q := by linarith
  have hTm : ∀ i j, AEMeasurable (fun x => |tOp P γ i j f x|) ν2 := fun i j =>
    continuous_abs.measurable.comp_aemeasurable
      ((memLp_rieszOp P hf i j).const_mul (frob γ / γ i j)).aestronglyMeasurable.aemeasurable
  have hlayer : ∀ i j, ∫⁻ x, ENNReal.ofReal (|tOp P γ i j f x| ^ q) ∂ν2
      = ENNReal.ofReal q * ∫⁻ t in Ioi 0, ν2 {x | t < |tOp P γ i j f x|}
          * ENNReal.ofReal (t ^ (q - 1)) := fun i j =>
    lintegral_rpow_eq_lintegral_meas_lt_mul ν2 (Eventually.of_forall fun x => abs_nonneg _)
      (hTm i j) hq0
  have hmeas_t : ∀ i j, Measurable fun t : ℝ => ν2 {x | t < |tOp P γ i j f x|} := by
    intro i j
    refine Antitone.measurable fun a b hab => measure_mono fun x hx => ?_
    exact lt_of_le_of_lt hab hx
  have hmeas_pow : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (q - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  -- step 1: collect the sums inside one lintegral
  have hcollect : ∑ i, ∑ j ∈ univ.erase i, ENNReal.ofReal (wθ γ i j) *
      ∫⁻ x, ENNReal.ofReal (|tOp P γ i j f x| ^ q) ∂ν2
      = ENNReal.ofReal q * ∫⁻ t in Ioi 0, (∑ i, ∑ j ∈ univ.erase i,
          ENNReal.ofReal (wθ γ i j) * ν2 {x | t < |tOp P γ i j f x|})
            * ENNReal.ofReal (t ^ (q - 1)) := by
    simp only [hlayer, sum_mul]
    symm
    have hm : ∀ i j, Measurable fun t : ℝ => ENNReal.ofReal (wθ γ i j) *
        ν2 {x | t < |tOp P γ i j f x|} * ENNReal.ofReal (t ^ (q - 1)) := fun i j =>
      (measurable_const.mul (hmeas_t i j)).mul hmeas_pow
    rw [lintegral_finsetSum' (f := fun i t => ∑ j ∈ univ.erase i, ENNReal.ofReal (wθ γ i j) *
        ν2 {x | t < |tOp P γ i j f x|} * ENNReal.ofReal (t ^ (q - 1))) _
      (fun i _ => (Finset.measurable_sum _ fun j _ => hm i j).aemeasurable), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum' (f := fun j t => ENNReal.ofReal (wθ γ i j) *
        ν2 {x | t < |tOp P γ i j f x|} * ENNReal.ofReal (t ^ (q - 1))) _
      (fun j _ => (hm i j).aemeasurable), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc (ENNReal.ofReal (wθ γ i j))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  -- step 2: pointwise bound by the kernel
  have hfi : Integrable f ν := hf.integrable (by norm_num)
  have hf2i : Integrable (fun s => f s ^ 2) ν := hf.integrable_sq
  have hk1 : ∀ t : ℝ, Integrable (fun s => if t < |f s| then |f s| else 0) ν := fun t =>
    hfi.abs.mono' (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hfm)) (continuous_abs.measurable.comp hfm)
      measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        split_ifs <;> simp [abs_nonneg])
  have hk2 : ∀ t : ℝ, Integrable (fun s => if |f s| ≤ t then f s ^ 2 else 0) ν := fun t =>
    hf2i.mono' (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hfm)
      measurable_const) (hfm.pow_const 2) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        split_ifs <;> simp [sq_nonneg])
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (∑ i, ∑ j ∈ univ.erase i,
      ENNReal.ofReal (wθ γ i j) * ν2 {x | t < |tOp P γ i j f x|}) * ENNReal.ofReal (t ^ (q - 1))
      ≤ ∫⁻ s, ENNReal.ofReal (kern q t (f s)) ∂ν := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have e1 : (∑ i, ∑ j ∈ univ.erase i,
        ENNReal.ofReal (wθ γ i j) * ν2 {x | t < |tOp P γ i j f x|})
        = ENNReal.ofReal (distF P γ f t) := by
      unfold distF
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (wθ_nonneg γ i j) measureReal_nonneg]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (wθ_nonneg γ i j) measureReal_nonneg]
      refine sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (wθ_nonneg γ i j), ofReal_measureReal]
    have e2 : ∫ s, kern q t (f s) ∂ν
        = 15 / (2 * t) * (∫ s, (if t < |f s| then |f s| else 0) ∂ν) * t ^ (q - 1)
          + 9 / t ^ 2 * (∫ s, (if |f s| ≤ t then f s ^ 2 else 0) ∂ν) * t ^ (q - 1) := by
      have i1 : Integrable (fun s => 15 / 2 * t ^ (q - 2) * (if t < |f s| then |f s| else 0)) ν :=
        (hk1 t).const_mul (15 / 2 * t ^ (q - 2))
      have i2 : Integrable (fun s => 9 * t ^ (q - 3) * (if |f s| ≤ t then f s ^ 2 else 0)) ν :=
        (hk2 t).const_mul (9 * t ^ (q - 3))
      unfold kern
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      have r1 : t ^ (q - 2) = t ^ (q - 1) / t := by
        rw [show q - 2 = (q - 1) - 1 by ring, Real.rpow_sub_one ht0.ne']
      have r2 : t ^ (q - 3) = t ^ (q - 1) / t ^ 2 := by
        rw [show q - 3 = (q - 1) - 2 by ring, Real.rpow_sub ht0, Real.rpow_two]
      rw [r1, r2]
      field_simp
    have hki : Integrable (fun s => kern q t (f s)) ν := by
      have i1 : Integrable (fun s => 15 / 2 * t ^ (q - 2) * (if t < |f s| then |f s| else 0)) ν :=
        (hk1 t).const_mul (15 / 2 * t ^ (q - 2))
      have i2 : Integrable (fun s => 9 * t ^ (q - 3) * (if |f s| ≤ t then f s ^ 2 else 0)) ν :=
        (hk2 t).const_mul (9 * t ^ (q - 3))
      exact (i1.add i2).congr (Eventually.of_forall fun s => by simp only [Pi.add_apply, kern])
    rw [e1, ← ENNReal.ofReal_mul (distF_nonneg P γ f t),
      ← ofReal_integral_eq_lintegral_ofReal hki
        (Eventually.of_forall fun s => kern_nonneg ht0.le _), e2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (distF_split P hω hf hfm ht0)
      (Real.rpow_nonneg ht0.le _)
  -- step 3: Tonelli and the kernel integral
  have hkm : AEMeasurable (Function.uncurry fun (t : ℝ) (s : Fin N → 𝒵) =>
      ENNReal.ofReal (kern q t (f s))) ((volume.restrict (Ioi (0 : ℝ))).prod ν) :=
    (ENNReal.measurable_ofReal.comp ((measurable_kern q).comp
      (measurable_fst.prodMk (hfm.comp measurable_snd)))).aemeasurable
  calc ∑ i, ∑ j ∈ univ.erase i, ENNReal.ofReal (wθ γ i j) *
        ∫⁻ x, ENNReal.ofReal (|tOp P γ i j f x| ^ q) ∂ν2
      = ENNReal.ofReal q * ∫⁻ t in Ioi 0, (∑ i, ∑ j ∈ univ.erase i,
          ENNReal.ofReal (wθ γ i j) * ν2 {x | t < |tOp P γ i j f x|})
            * ENNReal.ofReal (t ^ (q - 1)) := hcollect
    _ ≤ ENNReal.ofReal q * ∫⁻ t in Set.Ioi 0, ∫⁻ s, ENNReal.ofReal (kern q t (f s)) ∂ν :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi hpt)
    _ = ENNReal.ofReal q * ∫⁻ s, (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (kern q t (f s))) ∂ν := by
        rw [lintegral_lintegral_swap hkm]
    _ = ENNReal.ofReal q * ∫⁻ s, ENNReal.ofReal ((15 / (2 * (q - 1)) + 9 / (2 - q)) * |f s| ^ q) ∂ν := by
        simp_rw [lintegral_kern hq1 hq2]
    _ = ENNReal.ofReal (interpConst q) * ∫⁻ s, ENNReal.ofReal (|f s| ^ q) ∂ν := by
        have hc : 0 ≤ 15 / (2 * (q - 1)) + 9 / (2 - q) := by
          have : 0 < q - 1 := by linarith
          have : 0 < 2 - q := by linarith
          positivity
        simp_rw [ENNReal.ofReal_mul hc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hq0.le]
        congr 2
        unfold interpConst
        have : q - 1 ≠ 0 := by linarith
        have : 2 - q ≠ 0 := by linarith
        field_simp

omit [MeasurableSpace 𝒵] in
lemma interpConst_nonneg {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) : 0 ≤ interpConst q := by
  unfold interpConst
  have : 0 < q - 1 := by linarith
  have : 0 < 2 - q := by linarith
  have : 0 < q := by linarith
  positivity

lemma integrable_abs_rpow_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    Integrable (fun x => |g x| ^ q) μ := by
  have hle : ENNReal.ofReal q ≤ 2 := by
    have := ENNReal.ofReal_le_ofReal hq2
    simpa using this
  have h := (hg.mono_exponent hle).integrable_norm_rpow (by simpa using hq0)
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq0.le] at h
  simpa [Real.norm_eq_abs] using h

/-- Jensen on a probability space: `E|g| ≤ (E|g|^q)^{1/q}` for `1 ≤ q ≤ 2`, `g ∈ L²`. -/
lemma integral_abs_le_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ∫ x, |g x| ∂μ ≤ (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hgi : Integrable (fun x => |g x|) μ := (hg.integrable (by norm_num)).abs
  have hgq := integrable_abs_rpow_of_memLp_two hg hq0 hq2
  have hJ := ConvexOn.map_integral_le (μ := μ) (convexOn_rpow hq1)
    ((Real.continuous_rpow_const hq0.le).continuousOn) isClosed_Ici
    (Eventually.of_forall fun x => (abs_nonneg (g x) : (0 : ℝ) ≤ |g x|)) hgi hgq
  have h0 : 0 ≤ ∫ x, |g x| ∂μ := integral_nonneg fun x => abs_nonneg _
  calc ∫ x, |g x| ∂μ = ((∫ x, |g x| ∂μ) ^ q) ^ (1 / q) := by
        rw [one_div, Real.rpow_rpow_inv h0 hq0.ne']
    _ ≤ (∫ x, |g x| ^ q ∂μ) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hJ (by positivity)

/-- Weighted power mean over the off-diagonal pairs. -/
lemma power_mean_offDiag {N : ℕ} (w z : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hw1 : ∑ i, ∑ j ∈ univ.erase i, w i j = 1) (hz : ∀ i j, 0 ≤ z i j) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i, ∑ j ∈ univ.erase i, w i j * z i j
      ≤ (∑ i, ∑ j ∈ univ.erase i, w i j * z i j ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  rw [sum_erase_eq_sum_offDiag] at hw1 ⊢
  rw [sum_erase_eq_sum_offDiag (fun i j => w i j * z i j ^ q)]
  set S := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have h := Real.rpow_arith_mean_le_arith_mean_rpow S (fun p => w p.1 p.2) (fun p => z p.1 p.2)
    (fun p _ => hw _ _) hw1 (fun p _ => hz _ _) hq
  have h0 : 0 ≤ ∑ p ∈ S, w p.1 p.2 * z p.1 p.2 :=
    sum_nonneg fun p _ => mul_nonneg (hw _ _) (hz _ _)
  calc ∑ p ∈ S, w p.1 p.2 * z p.1 p.2 = ((∑ p ∈ S, w p.1 p.2 * z p.1 p.2) ^ q) ^ (1 / q) := by
        rw [one_div, Real.rpow_rpow_inv h0 hq0.ne']
    _ ≤ (∑ p ∈ S, w p.1 p.2 * z p.1 p.2 ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h (by positivity)

/-- **Eq. (4.8)**: `∑_{i ≠ j} γ_{ij} E|R_{ij} f| ≤ ‖Ω‖_F (A_q E|f|^q)^{1/q}` for `1 < q < 2`. -/
theorem sum_gamma_integral_rieszOp_le {γ : Fin N → Fin N → ℝ} (hγ : ∀ i j, 0 ≤ γ i j)
    {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N)) (hfm : Measurable f)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∑ i, ∑ j ∈ univ.erase i, γ i j * ∫ x, |rieszOp P i j f x| ∂((dataLaw P N).prod (dataLaw P N))
      ≤ frob γ * (interpConst q * ∫ s, |f s| ^ q ∂(dataLaw P N)) ^ (1 / q) := by
  set ν := dataLaw P N
  set ν2 := ν.prod ν
  have hq0 : 0 < q := by linarith
  have hA := interpConst_nonneg hq1 hq2
  have hfq := integrable_abs_rpow_of_memLp_two hf hq0 hq2.le
  have hIf : 0 ≤ ∫ s, |f s| ^ q ∂ν := integral_nonneg fun s => Real.rpow_nonneg (abs_nonneg _) _
  have hRHS : 0 ≤ frob γ * (interpConst q * ∫ s, |f s| ^ q ∂ν) ^ (1 / q) :=
    mul_nonneg (frob_nonneg γ) (Real.rpow_nonneg (mul_nonneg hA hIf) _)
  rcases (frob_nonneg γ).eq_or_lt with h0 | hω
  · have hall : ∀ i, ∀ j ∈ univ.erase i, γ i j = 0 := by
      have hs : ∑ i, ∑ j ∈ univ.erase i, γ i j ^ 2 = 0 := by rw [← frob_sq, ← h0]; ring
      intro i j hj
      have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => sq_nonneg (γ i j))).mp
        hs i (mem_univ i)
      have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (γ i j))).mp h1 j hj
      exact pow_eq_zero_iff two_ne_zero |>.mp h2
    rw [sum_eq_zero fun i _ => sum_eq_zero fun j hj => by rw [hall i j hj, zero_mul]]
    exact hRHS
  have hT2 : ∀ i j, MemLp (tOp P γ i j f) 2 ν2 := fun i j =>
    (memLp_rieszOp P hf i j).const_mul _
  have hTq : ∀ i j, Integrable (fun x => |tOp P γ i j f x| ^ q) ν2 := fun i j =>
    integrable_abs_rpow_of_memLp_two (hT2 i j) hq0 hq2.le
  -- (i) rewrite in terms of `T_Ω`
  have hi : ∀ i j, γ i j * ∫ x, |rieszOp P i j f x| ∂ν2
      = frob γ * (wθ γ i j * ∫ x, |tOp P γ i j f x| ∂ν2) := by
    intro i j
    have e : ∫ x, |tOp P γ i j f x| ∂ν2 = frob γ / γ i j * ∫ x, |rieszOp P i j f x| ∂ν2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [tOp, abs_mul, abs_of_nonneg (div_nonneg (frob_nonneg γ) (hγ i j))]
    rw [e]
    by_cases hg : γ i j = 0
    · simp [hg, wθ]
    · unfold wθ; field_simp
  -- (ii) Jensen for each pair
  have hii : ∀ i j, ∫ x, |tOp P γ i j f x| ∂ν2 ≤ (∫ x, |tOp P γ i j f x| ^ q ∂ν2) ^ (1 / q) :=
    fun i j => integral_abs_le_rpow (hT2 i j) hq1.le hq2.le
  -- (iv) Lemma 6 in real form
  have hiv : ∑ i, ∑ j ∈ univ.erase i, wθ γ i j * ∫ x, |tOp P γ i j f x| ^ q ∂ν2
      ≤ interpConst q * ∫ s, |f s| ^ q ∂ν := by
    have h6 : ∑ i, ∑ j ∈ univ.erase i, ENNReal.ofReal (wθ γ i j) *
        ∫⁻ x, ENNReal.ofReal (|tOp P γ i j f x| ^ q) ∂ν2
        ≤ ENNReal.ofReal (interpConst q) * ∫⁻ s, ENNReal.ofReal (|f s| ^ q) ∂ν :=
      lintegral_tOp_rpow_le P hω hf hfm hq1 hq2
    have eT : ∀ i j, ENNReal.ofReal (∫ x, |tOp P γ i j f x| ^ q ∂ν2)
        = ∫⁻ x, ENNReal.ofReal (|tOp P γ i j f x| ^ q) ∂ν2 := fun i j =>
      ofReal_integral_eq_lintegral_ofReal (hTq i j)
        (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    have ef : ENNReal.ofReal (∫ s, |f s| ^ q ∂ν) = ∫⁻ s, ENNReal.ofReal (|f s| ^ q) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hfq
        (Eventually.of_forall fun s => Real.rpow_nonneg (abs_nonneg _) _)
    have key : ENNReal.ofReal (∑ i, ∑ j ∈ univ.erase i, wθ γ i j * ∫ x, |tOp P γ i j f x| ^ q ∂ν2)
        ≤ ENNReal.ofReal (interpConst q * ∫ s, |f s| ^ q ∂ν) := by
      rw [ENNReal.ofReal_mul hA, ef, ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (wθ_nonneg γ i j) (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)]
      refine le_of_eq_of_le ?_ h6
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (wθ_nonneg γ i j)
        (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)]
      refine sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (wθ_nonneg γ i j), eT]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hIf)).mp key
  calc ∑ i, ∑ j ∈ univ.erase i, γ i j * ∫ x, |rieszOp P i j f x| ∂ν2
      = frob γ * ∑ i, ∑ j ∈ univ.erase i, wθ γ i j * ∫ x, |tOp P γ i j f x| ∂ν2 := by
        simp only [hi, mul_sum]
    _ ≤ frob γ * ∑ i, ∑ j ∈ univ.erase i, wθ γ i j *
          (∫ x, |tOp P γ i j f x| ^ q ∂ν2) ^ (1 / q) := by
        gcongr with i _ j _
        · exact wθ_nonneg γ i j
        · exact hii i j
    _ ≤ frob γ * (∑ i, ∑ j ∈ univ.erase i, wθ γ i j *
          ((∫ x, |tOp P γ i j f x| ^ q ∂ν2) ^ (1 / q)) ^ q) ^ (1 / q) := by
        gcongr
        exact power_mean_offDiag (wθ γ) _ (wθ_nonneg γ) (sum_wθ hω)
          (fun i j => Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _)
          hq1.le
    _ = frob γ * (∑ i, ∑ j ∈ univ.erase i, wθ γ i j * ∫ x, |tOp P γ i j f x| ^ q ∂ν2) ^ (1 / q) := by
        congr 2
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
    _ ≤ frob γ * (interpConst q * ∫ s, |f s| ^ q ∂ν) ^ (1 / q) := by
        gcongr
        exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (wθ_nonneg γ i j)
          (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)

end

end EMA
