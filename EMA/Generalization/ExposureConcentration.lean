/-
`thm:exposure_concentration` (appendix E, "Concentration of retained exposure").

`J_0, …, J_{n-1}` independent uniform indices in `{1, …, N}` (here `Fin N`, `N ≥ 1`),
deterministic `a_s ≥ 0`, exposure vector `x = ∑_s a_s e_{J_s} ∈ ℝ^N` (`EuclideanSpace ℝ (Fin N)`),
centered deviation `‖x - (∑_s a_s / N) 𝟙‖`.

* `unifFin N` : uniform law on `Fin N`.
* `exposure_second_moment` : `eq:exposure_second_moment`,
  `E‖x - (∑a/N)𝟙‖² = (1 - 1/N) ∑ a_s²`.
* `expoDev_boundedDiff` : changing only `J_s` changes the deviation by at most `√2 a_s`.
* `exposure_concentration_pi` / `exposure_concentration` : `eq:exposure_concentration`
  on the product space and for independent uniform indices on any probability space.
-/
import EMA.Auxiliary.BoundedDifferences

namespace EMA

open MeasureTheory ProbabilityTheory Real Finset

noncomputable section

/-- Uniform law on `Fin N`. -/
def unifFin (N : ℕ) : Measure (Fin N) := Measure.uniformOfFinset Finset.univ

lemma unifFin_real_singleton (N : ℕ) (i : Fin N) : (unifFin N).real {i} = (N : ℝ)⁻¹ := by
  simp [unifFin, Measure.real]

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (unifFin N) := by
  constructor
  rw [unifFin, Measure.uniformOfFinset_apply]
  have hN : (N : ENNReal) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [ENNReal.div_self hN (ENNReal.natCast_ne_top N)]

lemma integral_unifFin (N : ℕ) [NeZero N] (f : Fin N → ℝ) :
    ∫ i, f i ∂unifFin N = (N : ℝ)⁻¹ * ∑ i, f i := by
  rw [integral_fintype .of_finite]
  simp [unifFin_real_singleton, Finset.mul_sum]

variable {n N : ℕ}

/-- Product of uniform laws, the law of `n` independent uniform indices. -/
abbrev unifPi (n N : ℕ) : Measure (Fin n → Fin N) := Measure.pi fun _ => unifFin N

lemma integral_unifPi_coord [NeZero N] (s : Fin n) (f : Fin N → ℝ) :
    ∫ y, f (y s) ∂unifPi n N = (N : ℝ)⁻¹ * ∑ i, f i := by
  rw [integral_comp_eval (μ := fun _ : Fin n => unifFin N) (f := f)
    (Measurable.of_discrete).aestronglyMeasurable]
  exact integral_unifFin N f

lemma integral_unifPi_coord_mul [NeZero N] {s t : Fin n} (hst : s ≠ t) (f g : Fin N → ℝ) :
    ∫ y, f (y s) * g (y t) ∂unifPi n N
      = (∫ y, f (y s) ∂unifPi n N) * ∫ y, g (y t) ∂unifPi n N := by
  have hind := (iIndepFun_pi (μ := fun _ : Fin n => unifFin N) (X := fun _ i => i)
    (fun _ => aemeasurable_id)).indepFun hst
  have h2 := (hind.comp (Measurable.of_discrete (f := f)) (Measurable.of_discrete (f := g)))
  have := h2.integral_mul_eq_mul_integral
    ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply s)).aestronglyMeasurable
    ((Measurable.of_discrete (f := g)).comp (measurable_pi_apply t)).aestronglyMeasurable
  simpa [Function.comp_def] using this

/-- Exposure vector `x = ∑_s a_s e_{J_s}`. -/
def exposureVec (a : Fin n → ℝ) (y : Fin n → Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k => ∑ s, a s * if y s = k then 1 else 0

/-- All-ones vector `𝟙 ∈ ℝ^N`. -/
def onesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ => 1

/-- Centered exposure deviation `‖x - (∑_s a_s / N) 𝟙‖`. -/
def expoDev (a : Fin n → ℝ) (y : Fin n → Fin N) : ℝ :=
  ‖exposureVec a y - ((∑ s, a s) / N) • onesVec N‖

/-- Centered indicator `f_k(i) = 1_{i=k} - 1/N`. -/
def cInd (N : ℕ) (k i : Fin N) : ℝ := (if i = k then 1 else 0) - (N : ℝ)⁻¹

lemma expoDev_coord (a : Fin n → ℝ) (y : Fin n → Fin N) (k : Fin N) :
    (exposureVec a y - ((∑ s, a s) / N) • onesVec N) k = ∑ s, a s * cInd N k (y s) := by
  simp only [exposureVec, onesVec, cInd, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv,
    Finset.sum_mul]

lemma expoDev_sq (a : Fin n → ℝ) (y : Fin n → Fin N) :
    expoDev a y ^ 2 = ∑ k, (∑ s, a s * cInd N k (y s)) ^ 2 := by
  rw [expoDev, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [expoDev_coord, Real.norm_eq_abs, sq_abs]

lemma sum_cInd [NeZero N] (k : Fin N) : ∑ i, cInd N k i = 0 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [cInd, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma sum_cInd_sq [NeZero N] (k : Fin N) : ∑ i, cInd N k i ^ 2 = 1 - (N : ℝ)⁻¹ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hpt : ∀ i, cInd N k i ^ 2
      = (1 - 2 * (N : ℝ)⁻¹) * (if i = k then 1 else 0) + ((N : ℝ)⁻¹) ^ 2 := by
    intro i
    unfold cInd
    split_ifs <;> ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `eq:exposure_second_moment`: `E‖x - (∑a/N)𝟙‖² = (1 - 1/N) ∑_s a_s²` (any real `a_s`). -/
theorem exposure_second_moment [NeZero N] (a : Fin n → ℝ) :
    ∫ y, expoDev a y ^ 2 ∂unifPi n N = (1 - 1 / (N : ℝ)) * ∑ s, a s ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hexp : (fun y => expoDev a y ^ 2) = fun y => ∑ k, ∑ s, ∑ t,
      a s * a t * (cInd N k (y s) * cInd N k (y t)) := by
    funext y
    rw [expoDev_sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have hint : ∀ (f : (Fin n → Fin N) → ℝ), Integrable f (unifPi n N) :=
    fun f => .of_finite
  have hcov : ∀ k s t, ∫ y, cInd N k (y s) * cInd N k (y t) ∂unifPi n N
      = if s = t then (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) else 0 := by
    intro k s t
    split_ifs with hst
    · subst hst
      simp_rw [← sq]
      rw [integral_unifPi_coord s (fun i => cInd N k i ^ 2), sum_cInd_sq]
    · rw [integral_unifPi_coord_mul hst, integral_unifPi_coord s (cInd N k), sum_cInd]
      ring
  rw [hexp, integral_finsetSum _ fun k _ => hint _]
  simp_rw [integral_finsetSum _ fun _ _ => hint _, integral_const_mul, hcov]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

/-- Changing only `J_s` changes the exposure by `a_s(e_{J_s} - e_{J'_s})`, hence the centered
deviation by at most `√2 a_s` (`a_s ≥ 0`). -/
theorem expoDev_boundedDiff (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) :
    BoundedDiff (expoDev (N := N) a) (fun s => √2 * a s) := by
  intro y s w
  set y' := Function.update y s w
  have h1 : |expoDev a y - expoDev a y'| ≤ ‖exposureVec a y - exposureVec a y'‖ := by
    unfold expoDev
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    congr 1
    abel
  refine h1.trans ?_
  have hcoord : ∀ k, (exposureVec a y - exposureVec a y') k
      = a s * ((if y s = k then 1 else 0) - (if w = k then 1 else 0)) := by
    intro k
    simp only [exposureVec, PiLp.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_eq_single s]
    · simp [y']
    · intro r _ hr
      simp [y', Function.update_of_ne hr]
    · simp
  rw [EuclideanSpace.norm_eq]
  simp_rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum]
  have hle : ∑ k : Fin N, ((if y s = k then (1 : ℝ) else 0) - (if w = k then 1 else 0)) ^ 2 ≤ 2 := by
    calc ∑ k : Fin N, ((if y s = k then (1 : ℝ) else 0) - (if w = k then 1 else 0)) ^ 2
        ≤ ∑ k : Fin N, ((if y s = k then (1 : ℝ) else 0) + (if w = k then 1 else 0)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> norm_num
      _ = 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          simp; norm_num
  calc √(a s ^ 2 * ∑ k : Fin N, ((if y s = k then (1 : ℝ) else 0) - (if w = k then 1 else 0)) ^ 2)
      ≤ √(a s ^ 2 * 2) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    _ = √2 * a s := by
      rw [mul_comm, Real.sqrt_mul (by norm_num), Real.sqrt_sq (ha s)]

/-- `(E f)² ≤ E f²` on a probability space. -/
lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
    funext x; ring
  have i1 : Integrable (fun x => f x ^ 2 - 2 * c * f x) μ := hf2.sub (hf.const_mul _)
  rw [hexp, integral_add i1 (integrable_const _),
    integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul] at h0
  nlinarith

/-- `eq:exposure_concentration` on the product space of `n` independent uniform indices:
for `0 < η < 1` and `a_s ≥ 0`, the event
`‖x - (∑a/N)𝟙‖ > (√(1 - 1/N) + √(log(1/η))) √(∑ a_s²)` has probability at most `η`;
equivalently the bound holds with probability at least `1 - η`. -/
theorem exposure_concentration_pi [NeZero N] (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    (unifPi n N).real {y | (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) * √(∑ s, a s ^ 2)
        < expoDev a y} ≤ η ∧
    1 - η ≤ (unifPi n N).real {y | expoDev a y
        ≤ (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) * √(∑ s, a s ^ 2)} := by
  set S := ∑ s, a s ^ 2 with hSdef
  set bound := (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) * √S with hbdef
  have hmain : (unifPi n N).real {y | bound < expoDev a y} ≤ η := by
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun s _ => sq_nonneg (a s) : 0 ≤ S) with hS | hS
    · -- all weights vanish: the exposure is zero
      have ha0 : ∀ s, a s = 0 := fun s => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg (a s)).1 hS.symm s
          (Finset.mem_univ s)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hempty : {y : Fin n → Fin N | bound < expoDev a y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have : expoDev a y = 0 := by
          have h2 := expoDev_sq a y
          simp only [ha0, zero_mul, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow] at h2
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
        rw [this, hbdef]
        positivity
      rw [hempty]
      simp [hη0.le]
    · -- McDiarmid with `c_s = √2 a_s`
      replace hS : 0 < S := hS
      have hbd := expoDev_boundedDiff (N := N) a ha
      have hsub := hasSubgaussianMGF_of_boundedDiff (fun _ : Fin n => unifFin N)
        (Measurable.of_discrete (f := expoDev (N := N) a)) hbd
      have hc2 : ∑ s, (√2 * a s) ^ 2 = 2 * S := by
        rw [hSdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      set E := ∫ y, expoDev a y ∂unifPi n N
      have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
      set u := √(S * Real.log (1 / η)) with hudef
      have htail := hsub.measure_ge_le (Real.sqrt_nonneg (S * Real.log (1 / η)))
      rw [hc2, Real.coe_toNNReal _ (by positivity)] at htail
      have hexp : -u ^ 2 / (2 * (2 * S / 4)) = -Real.log (1 / η) := by
        rw [hudef, Real.sq_sqrt (mul_nonneg hS.le hlog)]
        field_simp
        ring
      rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one] at htail
      -- `E ≤ √((1 - 1/N) S)`
      have hE : E ≤ √(1 - 1 / (N : ℝ)) * √S := by
        rw [← Real.sqrt_mul' _ hS.le]
        have h2 := sq_integral_le_integral_sq (μ := unifPi n N) (f := expoDev a) .of_finite
          .of_finite
        rw [exposure_second_moment] at h2
        calc E ≤ |E| := le_abs_self _
          _ = √(E ^ 2) := (Real.sqrt_sq_eq_abs E).symm
          _ ≤ √((1 - 1 / (N : ℝ)) * S) := Real.sqrt_le_sqrt h2
      have hu : u = √(Real.log (1 / η)) * √S := by
        rw [hudef, mul_comm, Real.sqrt_mul hlog]
      have h' : √(S * Real.log (1 / η)) = √(Real.log (1 / η)) * √S := by rw [← hudef]; exact hu
      refine le_trans (measureReal_mono ?_) htail
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [hbdef, add_mul] at hy
      linarith [hE, h']
  refine ⟨hmain, ?_⟩
  have hcompl : {y | expoDev (N := N) a y ≤ bound} = {y | bound < expoDev a y}ᶜ := by
    ext y; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith

/-- `eq:exposure_concentration` for independent uniform indices `J_0, …, J_{n-1}` on an
arbitrary probability space (`iIndepFun J P`, each `J_s` with law `unifFin N`). -/
theorem exposure_concentration [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Fin n → Ω → Fin N} (hJ : ∀ s, Measurable (J s))
    (hind : iIndepFun J P) (hunif : ∀ s, P.map (J s) = unifFin N)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    1 - η ≤ P.real {ω | ‖exposureVec a (fun s => J s ω) - ((∑ s, a s) / N) • onesVec N‖
        ≤ (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) * √(∑ s, a s ^ 2)} := by
  have hlaw := (iIndepFun_iff_map_fun_eq_pi_map (fun s => (hJ s).aemeasurable)).1 hind
  simp_rw [hunif] at hlaw
  have hJv : Measurable fun ω s => J s ω := measurable_pi_iff.mpr hJ
  have := map_measureReal_apply (μ := P) hJv (s := {y | expoDev (N := N) a y
      ≤ (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) * √(∑ s, a s ^ 2)})
    (Set.toFinite _).measurableSet
  rw [hlaw] at this
  have hpi := (exposure_concentration_pi (N := N) a ha hη0 hη1).2
  rw [this] at hpi
  exact hpi

end

end EMA
