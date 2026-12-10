/-
Bounded-differences (McDiarmid) inequality, appendix E `lem:bounded_differences`.

Setting: `Z_1, …, Z_N` independent with values in a measurable space `𝒵` and laws `μ_i`; the
canonical model is the product space `(Fin N → 𝒵, ⨂_i μ_i)`.

* `integral_pi_succ` : Fubini splitting of `Measure.pi` over `Fin (n+1)` into the first
  coordinate and the rest.
* `mgf_le_of_boundedDifferences` : `E exp(λ(g - Eg)) ≤ exp(λ² ∑ c_i² / 8)`.
* `bounded_differences_pi` : the two-sided tail bound on the product space.
* `bounded_differences` : the statement for independent random variables `Z_i` on an arbitrary
  probability space (via the joint law).
-/
import Mathlib

namespace EMA

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Fubini splitting of a product measure over `Fin (n+1)`. -/
lemma integral_pi_succ {n : ℕ} (μ : Fin (n + 1) → Measure 𝒵) [∀ i, IsProbabilityMeasure (μ i)]
    (F : (Fin (n + 1) → 𝒵) → ℝ) (hF : Integrable F (Measure.pi μ)) :
    ∫ x, F x ∂Measure.pi μ
      = ∫ y, ∫ z, F (Fin.cons z y) ∂μ 0 ∂(Measure.pi fun j : Fin n => μ j.succ) := by
  have h := measurePreserving_piFinSuccAbove μ 0
  simp only [Fin.succAbove_zero] at h
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒵) 0
  have hsymm : ∀ p : 𝒵 × (Fin n → 𝒵), e.symm p = Fin.cons p.1 p.2 := by
    intro p
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  have h1 := h.integral_comp' (fun p => F (e.symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  have hint : Integrable (fun p => F (e.symm p))
      ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
    have := (h.symm e).integrable_comp_emb e.symm.measurableEmbedding (g := F)
    exact this.2 hF
  rw [h1, integral_prod_symm _ hint]
  simp only [hsymm]

/-- Bounded differences: changing only the `i`th input changes `g` by at most `c i`. -/
def BoundedDiff {n : ℕ} (g : (Fin n → 𝒵) → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ x i z, |g x - g (Function.update x i z)| ≤ c i

lemma measurable_cons_prod {n : ℕ} :
    Measurable (fun p : 𝒵 × (Fin n → 𝒵) => (Fin.cons p.1 p.2 : Fin (n + 1) → 𝒵)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

omit [MeasurableSpace 𝒵] in
lemma BoundedDiff.cons {n : ℕ} {g : (Fin (n + 1) → 𝒵) → ℝ} {c : Fin (n + 1) → ℝ}
    (hg : BoundedDiff g c) (z : 𝒵) :
    BoundedDiff (fun y => g (Fin.cons z y)) (fun j => c j.succ) := by
  intro y j w
  simp only
  rw [Fin.cons_update]
  exact hg _ _ _

omit [MeasurableSpace 𝒵] in
/-- Bounded differences give `|g x - g y| ≤ ∑_i c_i`. -/
lemma BoundedDiff.abs_sub_le {n : ℕ} {g : (Fin n → 𝒵) → ℝ} {c : Fin n → ℝ}
    (hg : BoundedDiff g c) (x y : Fin n → 𝒵) : |g x - g y| ≤ ∑ i, c i := by
  induction n with
  | zero => simp [Subsingleton.elim x y]
  | succ n ih =>
    have h1 : |g x - g (Function.update x 0 (y 0))| ≤ c 0 := hg x 0 (y 0)
    have hx : Function.update x 0 (y 0) = Fin.cons (y 0) (Fin.tail x) := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      rw [Fin.update_cons_zero]
    have h2 := ih (hg.cons (y 0)) (Fin.tail x) (Fin.tail y)
    simp only [Fin.cons_self_tail] at h2
    rw [Fin.sum_univ_succ]
    rw [hx] at h1
    calc |g x - g y| ≤ |g x - g (Fin.cons (y 0) (Fin.tail x))|
          + |g (Fin.cons (y 0) (Fin.tail x)) - g y| := _root_.abs_sub_le _ _ _
      _ ≤ c 0 + ∑ j : Fin n, c j.succ := add_le_add h1 h2

omit [MeasurableSpace 𝒵] in
lemma BoundedDiff.nonneg {n : ℕ} {g : (Fin n → 𝒵) → ℝ} {c : Fin n → ℝ}
    (hg : BoundedDiff g c) [Nonempty 𝒵] (i : Fin n) : 0 ≤ c i := by
  obtain ⟨z⟩ := ‹Nonempty 𝒵›
  exact (abs_nonneg _).trans (hg (fun _ => z) i z)

/-- **Moment-generating function bound** behind McDiarmid's inequality: for a product of
probability measures and measurable `g` with bounded differences `c`,
`E exp(λ(g - Eg)) ≤ exp(λ² ∑_i c_i² / 8)`. -/
theorem mgf_le_of_boundedDiff {n : ℕ} (μ : Fin n → Measure 𝒵) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (Fin n → 𝒵) → ℝ} (hg : Measurable g) {c : Fin n → ℝ} (hc : BoundedDiff g c) (t : ℝ) :
    ∫ x, exp (t * (g x - ∫ y, g y ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  induction n with
  | zero =>
    have hconst : ∀ x : Fin 0 → 𝒵, g x = g (fun i => Fin.elim0 i) :=
      fun x => congrArg g (Subsingleton.elim _ _)
    simp_rw [hconst]
    simp
  | succ n ih =>
    have : Nonempty 𝒵 := nonempty_of_isProbabilityMeasure (μ 0)
    obtain ⟨z0⟩ := ‹Nonempty 𝒵›
    set x0 : Fin (n + 1) → 𝒵 := fun _ => z0
    set B : ℝ := |g x0| + ∑ i, c i with hBdef
    have hgb : ∀ x, |g x| ≤ B := by
      intro x
      have := hc.abs_sub_le x x0
      calc |g x| = |(g x - g x0) + g x0| := by ring_nf
        _ ≤ |g x - g x0| + |g x0| := abs_add_le _ _
        _ ≤ B := by rw [hBdef]; linarith
    have hgi : Integrable g (Measure.pi μ) :=
      Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hgb x)
    set E := ∫ x, g x ∂Measure.pi μ with hEdef
    have hEb : |E| ≤ B := by
      rw [hEdef]
      have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
        (ae_of_all _ fun x => (by rw [Real.norm_eq_abs]; exact hgb x : ‖g x‖ ≤ B))
      simpa using this
    -- sections and conditional mean over the first coordinate
    have hGm : Measurable fun p : 𝒵 × (Fin n → 𝒵) => g (Fin.cons p.1 p.2) :=
      hg.comp measurable_cons_prod
    have hsecm : ∀ y : Fin n → 𝒵, Measurable fun z => g (Fin.cons z y) :=
      fun y => hGm.comp (measurable_id.prodMk measurable_const)
    have hsec : ∀ y : Fin n → 𝒵, Integrable (fun z => g (Fin.cons z y)) (μ 0) := fun y =>
      Integrable.of_bound (hsecm y).aestronglyMeasurable B (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hgb _)
    set h : (Fin n → 𝒵) → ℝ := fun y => ∫ z, g (Fin.cons z y) ∂μ 0 with hhdef
    have hhm : Measurable h :=
      (hGm.stronglyMeasurable.integral_prod_left' (μ := μ 0)).measurable
    have hhb : BoundedDiff h (fun j => c j.succ) := by
      intro y j w
      simp only [hhdef]
      rw [← integral_sub (hsec y) (hsec _)]
      have := norm_integral_le_of_norm_le_const (μ := μ 0)
        (f := fun z => g (Fin.cons z y) - g (Fin.cons z (Function.update y j w)))
        (C := c j.succ) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, Fin.cons_update]
          exact hc _ _ _)
      simpa using this
    have hEh : E = ∫ y, h y ∂(Measure.pi fun j : Fin n => μ j.succ) :=
      integral_pi_succ μ g hgi
    -- integrability of the exponential moment
    have hexpi : Integrable (fun x => exp (t * (g x - E))) (Measure.pi μ) := by
      refine Integrable.of_bound (by fun_prop) (exp (|t| * (B + B))) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      calc t * (g x - E) ≤ |t * (g x - E)| := le_abs_self _
        _ = |t| * |g x - E| := abs_mul _ _
        _ ≤ |t| * (B + B) := by
          gcongr
          calc |g x - E| ≤ |g x| + |E| := abs_sub _ _
            _ ≤ B + B := add_le_add (hgb x) hEb
    have hsplit := integral_pi_succ μ (fun x => exp (t * (g x - E))) hexpi
    -- Hoeffding's lemma on the first coordinate
    have hinner : ∀ y : Fin n → 𝒵, ∫ z, exp (t * (g (Fin.cons z y) - E)) ∂μ 0
        ≤ exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t * (h y - E)) := by
      intro y
      have hfac : (fun z => exp (t * (g (Fin.cons z y) - E)))
          = fun z => exp (t * (g (Fin.cons z y) - h y)) * exp (t * (h y - E)) := by
        funext z
        rw [← exp_add]
        ring_nf
      rw [hfac, integral_mul_const]
      gcongr
      -- range of the section
      have hbdd : BddBelow (Set.range fun z => g (Fin.cons z y)) := by
        refine ⟨g (Fin.cons z0 y) - c 0, ?_⟩
        rintro _ ⟨z, rfl⟩
        have := hc (Fin.cons z y) 0 z0
        rw [Fin.update_cons_zero] at this
        linarith [abs_le.mp this]
      set a := ⨅ z, g (Fin.cons z y) with hadef
      have hlo : ∀ z, a ≤ g (Fin.cons z y) := fun z => ciInf_le hbdd z
      have hhi : ∀ z, g (Fin.cons z y) ≤ a + c 0 := by
        intro z
        have : g (Fin.cons z y) - c 0 ≤ a := by
          refine le_ciInf fun z' => ?_
          have := hc (Fin.cons z y) 0 z'
          rw [Fin.update_cons_zero] at this
          linarith [abs_le.mp this]
        linarith
      set X : 𝒵 → ℝ := fun z => g (Fin.cons z y) - h y with hXdef
      have hXm : AEMeasurable X (μ 0) := ((hsecm y).sub measurable_const).aemeasurable
      have hXb : ∀ᵐ z ∂μ 0, X z ∈ Set.Icc (a - h y) (a + c 0 - h y) :=
        ae_of_all _ fun z => ⟨by simp only [hXdef]; linarith [hlo z],
          by simp only [hXdef]; linarith [hhi z]⟩
      have hX0 : (μ 0)[X] = 0 := by
        simp only [hXdef]
        rw [integral_sub (hsec y) (integrable_const _)]
        simp [hhdef]
      have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hXm hXb hX0
      have hmgf := hsub.mgf_le t
      simp only [mgf] at hmgf
      refine hmgf.trans (le_of_eq ?_)
      congr 1
      have h1 : (a + c 0 - h y) - (a - h y) = c 0 := by ring
      rw [h1]
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
        div_pow, sq_abs]
      ring
    -- assemble
    have hhint : Integrable (fun y => exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t * (h y - E)))
        (Measure.pi fun j : Fin n => μ j.succ) := by
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound (by fun_prop) (exp (|t| * (B + B))) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      have hhy : |h y| ≤ B := by
        have := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun z => g (Fin.cons z y))
          (ae_of_all _ fun z => (by rw [Real.norm_eq_abs]; exact hgb _ :
            ‖g (Fin.cons z y)‖ ≤ B))
        simpa [hhdef] using this
      calc t * (h y - E) ≤ |t * (h y - E)| := le_abs_self _
        _ = |t| * |h y - E| := abs_mul _ _
        _ ≤ |t| * (B + B) := by
          gcongr
          calc |h y - E| ≤ |h y| + |E| := abs_sub _ _
            _ ≤ B + B := add_le_add hhy hEb
    have hih := ih (fun j => μ j.succ) hhm hhb
    rw [← hEh] at hih
    calc ∫ x, exp (t * (g x - E)) ∂Measure.pi μ
        = ∫ y, ∫ z, exp (t * (g (Fin.cons z y) - E)) ∂μ 0
            ∂(Measure.pi fun j : Fin n => μ j.succ) := hsplit
      _ ≤ ∫ y, exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t * (h y - E))
            ∂(Measure.pi fun j : Fin n => μ j.succ) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun z => (exp_pos _).le)
            hhint (ae_of_all _ hinner)
      _ = exp (t ^ 2 * c 0 ^ 2 / 8) * ∫ y, exp (t * (h y - E))
            ∂(Measure.pi fun j : Fin n => μ j.succ) := integral_const_mul _ _
      _ ≤ exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t ^ 2 * (∑ j : Fin n, c j.succ ^ 2) / 8) := by
          gcongr
      _ = exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
          rw [← exp_add, Fin.sum_univ_succ]
          ring_nf

/-- A function with bounded differences on a product of probability spaces is bounded. -/
lemma BoundedDiff.exists_bound {n : ℕ} (μ : Fin n → Measure 𝒵) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (Fin n → 𝒵) → ℝ} {c : Fin n → ℝ} (hc : BoundedDiff g c) :
    ∃ B, ∀ x, |g x| ≤ B := by
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  refine ⟨|g x0| + ∑ i, c i, fun x => ?_⟩
  have := hc.abs_sub_le x x0
  calc |g x| = |(g x - g x0) + g x0| := by ring_nf
    _ ≤ |g x - g x0| + |g x0| := abs_add_le _ _
    _ ≤ |g x0| + ∑ i, c i := by linarith

/-- The centered function `g - E g` has a sub-Gaussian moment generating function with
variance proxy `∑_i c_i² / 4` (Hoeffding's lemma iterated over the coordinates). -/
theorem hasSubgaussianMGF_of_boundedDiff {n : ℕ} (μ : Fin n → Measure 𝒵)
    [∀ i, IsProbabilityMeasure (μ i)] {g : (Fin n → 𝒵) → ℝ} (hg : Measurable g)
    {c : Fin n → ℝ} (hc : BoundedDiff g c) :
    HasSubgaussianMGF (fun x => g x - ∫ y, g y ∂Measure.pi μ)
      (Real.toNNReal ((∑ i, c i ^ 2) / 4)) (Measure.pi μ) where
  integrable_exp_mul t := by
    obtain ⟨B, hB⟩ := hc.exists_bound μ
    set E := ∫ y, g y ∂Measure.pi μ
    refine Integrable.of_bound (by fun_prop) (exp (|t| * (B + |E|))) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    calc t * (g x - E) ≤ |t * (g x - E)| := le_abs_self _
      _ = |t| * |g x - E| := abs_mul _ _
      _ ≤ |t| * (B + |E|) := by
        gcongr
        calc |g x - E| ≤ |g x| + |E| := abs_sub _ _
          _ ≤ B + |E| := by linarith [hB x]
  mgf_le t := by
    refine (mgf_le_of_boundedDiff μ hg hc t).trans (le_of_eq ?_)
    congr 1
    rw [Real.coe_toNNReal _ (by positivity)]
    ring

private lemma exponent_eq (x S : ℝ) : -x ^ 2 / (2 * (S / 4)) = -2 * x ^ 2 / S := by
  rcases eq_or_ne S 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- `lem:bounded_differences` on the product space `(Fin N → 𝒵, ⨂_i μ_i)`: for measurable `g`
with bounded differences `c_i` and `x > 0`,
`P(|g - E g| ≥ x) ≤ 2 exp(-2x² / ∑_i c_i²)`; and if all `c_i = 0`, then `g - E g = 0`
(everywhere, hence almost surely). -/
theorem bounded_differences_pi {N : ℕ} (μ : Fin N → Measure 𝒵) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (Fin N → 𝒵) → ℝ} (hg : Measurable g) {c : Fin N → ℝ} (hc : BoundedDiff g c) :
    (∀ x : ℝ, 0 < x →
      (Measure.pi μ).real {ω | x ≤ |g ω - ∫ y, g y ∂Measure.pi μ|}
        ≤ 2 * exp (-2 * x ^ 2 / ∑ i, c i ^ 2)) ∧
    ((∀ i, c i = 0) → ∀ ω, g ω - ∫ y, g y ∂Measure.pi μ = 0) := by
  have hsub := hasSubgaussianMGF_of_boundedDiff μ hg hc
  refine ⟨fun x hx => ?_, fun h0 ω => ?_⟩
  · set E := ∫ y, g y ∂Measure.pi μ
    have hsubset : {ω | x ≤ |g ω - E|} ⊆
        {ω | x ≤ g ω - E} ∪ {ω | x ≤ -(g ω - E)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rcases le_abs'.mp hω with h | h
      · right; simp only [Set.mem_ofPred_eq]; linarith
      · left; exact h
    have h1 := hsub.measure_ge_le hx.le
    have h2 := hsub.neg.measure_ge_le hx.le
    rw [Real.coe_toNNReal _ (by positivity), exponent_eq] at h1 h2
    calc (Measure.pi μ).real {ω | x ≤ |g ω - E|}
        ≤ (Measure.pi μ).real ({ω | x ≤ g ω - E} ∪ {ω | x ≤ -(g ω - E)}) :=
          measureReal_mono hsubset
      _ ≤ (Measure.pi μ).real {ω | x ≤ g ω - E} + (Measure.pi μ).real {ω | x ≤ -(g ω - E)} :=
          measureReal_union_le _ _
      _ ≤ exp (-2 * x ^ 2 / ∑ i, c i ^ 2) + exp (-2 * x ^ 2 / ∑ i, c i ^ 2) :=
          add_le_add h1 (by simpa using h2)
      _ = 2 * exp (-2 * x ^ 2 / ∑ i, c i ^ 2) := by ring
  · have hconst : ∀ y, g y = g ω := by
      intro y
      have := hc.abs_sub_le y ω
      simp only [h0, Finset.sum_const_zero] at this
      linarith [abs_nonneg (g y - g ω), abs_le.mp this]
    simp_rw [hconst]
    simp

/-- `lem:bounded_differences` for independent random variables `Z_1, …, Z_N` (measurable,
values in `𝒵`) on an arbitrary probability space: for measurable `g` with bounded differences
`c_i` (changing only the `i`th input changes `g` by at most `c_i`) and `x > 0`,
`P(|g(Z) - E g(Z)| ≥ x) ≤ 2 exp(-2x²/∑ c_i²)`; if all `c_i = 0` the deviation vanishes a.s. -/
theorem bounded_differences {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → 𝒵} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) {g : (Fin N → 𝒵) → ℝ} (hg : Measurable g) {c : Fin N → ℝ}
    (hc : BoundedDiff g c) :
    (∀ x : ℝ, 0 < x →
      P.real {ω | x ≤ |g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P|}
        ≤ 2 * exp (-2 * x ^ 2 / ∑ i, c i ^ 2)) ∧
    ((∀ i, c i = 0) → ∀ᵐ ω ∂P, g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P = 0) := by
  have hlaw := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)).1 hind
  have hZv : Measurable fun ω i => Z i ω := measurable_pi_iff.mpr hZ
  have hE : ∫ ω', g (fun i => Z i ω') ∂P = ∫ y, g y ∂Measure.pi (fun i => P.map (Z i)) := by
    rw [← hlaw, integral_map hZv.aemeasurable hg.aestronglyMeasurable]
  have hpi := bounded_differences_pi (fun i => P.map (Z i)) hg hc
  refine ⟨fun x hx => ?_, fun h0 => ae_of_all _ fun ω => ?_⟩
  · rw [hE]
    have hs : MeasurableSet {y : Fin N → 𝒵 |
        x ≤ |g y - ∫ y, g y ∂Measure.pi (fun i => P.map (Z i))|} :=
      measurableSet_le measurable_const ((hg.sub measurable_const).abs)
    have := map_measureReal_apply (μ := P) hZv hs
    rw [hlaw] at this
    calc P.real {ω | x ≤ |g (fun i => Z i ω)
            - ∫ y, g y ∂Measure.pi (fun i => P.map (Z i))|}
        = P.real ((fun ω i => Z i ω) ⁻¹' {y : Fin N → 𝒵 |
            x ≤ |g y - ∫ y, g y ∂Measure.pi (fun i => P.map (Z i))|}) := rfl
      _ = _ := this.symm
      _ ≤ _ := hpi.1 x hx
  · rw [hE]
    exact hpi.2 h0 _

/-- `lem:bounded_differences` with possibly different value spaces `𝒵_i` (the general form of the
lemma). Reduction to `bounded_differences`: embed `Z_i` into the common space `∏_j 𝒵_j` by
`z ↦ update z₀ i z` and evaluate `g` on the diagonal `x ↦ (x_i i)_i`. -/
theorem bounded_differences_dep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {𝒵 : Fin N → Type*} [∀ i, MeasurableSpace (𝒵 i)]
    {Z : ∀ i, Ω → 𝒵 i} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    {g : (∀ i, 𝒵 i) → ℝ} (hg : Measurable g) {c : Fin N → ℝ}
    (hc : ∀ x i z, |g x - g (Function.update x i z)| ≤ c i) :
    (∀ x : ℝ, 0 < x →
      P.real {ω | x ≤ |g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P|}
        ≤ 2 * exp (-2 * x ^ 2 / ∑ i, c i ^ 2)) ∧
    ((∀ i, c i = 0) → ∀ᵐ ω ∂P, g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P = 0) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let z₀ : ∀ j, 𝒵 j := fun j => Z j ω₀
  let Z' : Fin N → Ω → (∀ j, 𝒵 j) := fun i ω => Function.update z₀ i (Z i ω)
  have hZ' : ∀ i, Measurable (Z' i) := fun i => (measurable_update z₀).comp (hZ i)
  have hind' : iIndepFun Z' P := hind.comp (fun i => Function.update z₀ i)
    (fun i => measurable_update z₀)
  let g' : (Fin N → ∀ j, 𝒵 j) → ℝ := fun x => g (fun i => x i i)
  have hg' : Measurable g' := by
    refine hg.comp (measurable_pi_iff.mpr fun i => ?_)
    exact (measurable_pi_apply i).comp (measurable_pi_apply (X := fun _ : Fin N => ∀ j, 𝒵 j) i)
  have hc' : BoundedDiff g' c := by
    intro x i z
    have hdiag : (fun k => Function.update x i z k k) = Function.update (fun k => x k k) i (z i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    show |g (fun k => x k k) - g (fun k => Function.update x i z k k)| ≤ c i
    rw [hdiag]
    exact hc _ _ _
  have hdiagZ : ∀ ω, g' (fun i => Z' i ω) = g (fun i => Z i ω) := fun ω => by
    simp [g', Z']
  have key := bounded_differences hZ' hind' hg' hc'
  simp only [hdiagZ] at key
  exact key

end

end EMA
