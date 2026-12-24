/-
Conditional second moments in a real Hilbert space (appendix E, `lem:conditional_second_moments`).

Setting: `(Ω, m₀, μ)` a finite measure space (in applications a probability space), `m ≤ m₀` a
sub-σ-algebra (the paper's `𝒢`), `E` a complete real inner product space (paper: `ℝ^d` for the
first display, a real Hilbert space for the second). Conditional expectations are Mathlib's
`μ[f | m]`, defined up to `μ`-a.e. equality; conditional identities are stated `μ`-a.e.

* `integrable_inner_of_memLp` : `⟪f, g⟫ ∈ L¹` for `f, g ∈ L²`.
* `condExp_inner_centered` : conditional centering, `E[⟪Z, x - E[x|𝒢]⟫ | 𝒢] = 0` a.e. for
  `𝒢`-measurable `Z ∈ L²`.
* `integral_inner_centered` : its unconditional form `E⟪Z, x - E[x|𝒢]⟫ = 0`.
* `conditional_quadratic_decomposition` : `eq:conditional_quadratic_decomposition`.
* `conditional_variance_identity` : `eq:conditional_variance_identity`.
* `conditional_weighted_moment` : `eq:conditional_weighted_moment`.
-/
import Mathlib

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- Jensen's second-moment inequality for real integrable random variables. -/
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

variable {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `|⟪a, b⟫| ≤ ‖a‖² + ‖b‖²`. -/
lemma abs_inner_le_sq_add_sq (a b : E) : ‖⟪a, b⟫‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [Real.norm_eq_abs]
  calc |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
    _ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- The pointwise inner product of two `L²` functions is integrable. -/
lemma integrable_inner_of_memLp {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
  have hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (hf2.add hg2).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ω => abs_inner_le_sq_add_sq (f ω) (g ω)

omit [InnerProductSpace ℝ E] in
/-- `‖f‖²` is integrable for `f ∈ L²`. -/
lemma integrable_norm_sq_of_memLp {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- Cauchy–Schwarz in `L²`: `E⟪f, g⟫ ≤ (E‖f‖²)^{1/2} (E‖g‖²)^{1/2}`. -/
lemma integral_inner_le_sqrt {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ⟪f ω, g ω⟫ ∂μ ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂μ) * √(∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hfg : Integrable (fun ω => ‖f ω‖ * ‖g ω‖) μ := by
    refine ((integrable_norm_sq_of_memLp hf).add (integrable_norm_sq_of_memLp hg)).mono'
      (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]
  have h1 : ∫ ω, ⟪f ω, g ω⟫ ∂μ ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ :=
    integral_mono (integrable_inner_of_memLp hf hg) hfg fun ω => real_inner_le_norm _ _
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun ω => ‖f ω‖) (g := fun ω => ‖g ω‖)
    (Filter.Eventually.of_forall fun ω => norm_nonneg _)
    (Filter.Eventually.of_forall fun ω => norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  have e : ∀ h : Ω → E, (∫ ω, ‖h ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = √(∫ ω, ‖h ω‖ ^ 2 ∂μ) := by
    intro h
    rw [Real.sqrt_eq_rpow]
    congr 2
    funext ω
    exact Real.rpow_two _
  rw [e f, e g] at h2
  exact h1.trans h2

/-- Minkowski's inequality in `L²`, squared form: for nonnegative coefficients,
`E‖∑ a_t f_t‖² ≤ (∑ a_t (E‖f_t‖²)^{1/2})²`. -/
lemma integral_norm_sum_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ t ∈ s, 0 ≤ a t)
    {f : ι → Ω → E} (hf : ∀ t ∈ s, MemLp (f t) 2 μ) :
    ∫ ω, ‖∑ t ∈ s, a t • f t ω‖ ^ 2 ∂μ ≤ (∑ t ∈ s, a t * √(∫ ω, ‖f t ω‖ ^ 2 ∂μ)) ^ 2 := by
  have hexp : (fun ω => ‖∑ t ∈ s, a t • f t ω‖ ^ 2) =
      fun ω => ∑ i ∈ s, ∑ j ∈ s, a i * a j * ⟪f i ω, f j ω⟫ := by
    funext ω
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (f i ω) (f j ω)]
    ring
  rw [hexp, integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
    (integrable_inner_of_memLp (hf i hi) (hf j hj)).const_mul _]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => (integrable_inner_of_memLp (hf i hi) (hf j hj)).const_mul _]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_const_mul]
  have := integral_inner_le_sqrt (hf i hi) (hf j hj)
  have hij : 0 ≤ a i * a j := mul_nonneg (ha i hi) (ha j hj)
  calc a i * a j * ∫ ω, ⟪f i ω, f j ω⟫ ∂μ
      ≤ a i * a j * (√(∫ ω, ‖f i ω‖ ^ 2 ∂μ) * √(∫ ω, ‖f j ω‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left this hij
    _ = _ := by ring

variable [CompleteSpace E]

/-- Conditional centering: for `𝒢`-measurable `Z ∈ L²` and `x ∈ L²`,
`E[⟪Z, x - E[x|𝒢]⟫ | 𝒢] = 0` almost everywhere. -/
theorem condExp_inner_centered [IsFiniteMeasure μ] (hm : m ≤ m₀) {Z x : Ω → E}
    (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hx : MemLp x 2 μ) :
    μ[fun ω => ⟪Z ω, x ω - μ[x | m] ω⟫ | m] =ᵐ[μ] 0 := by
  have hc : MemLp (μ[x | m]) 2 μ := hx.condExp (by norm_num)
  have hD : MemLp (fun ω => x ω - μ[x | m] ω) 2 μ := hx.sub hc
  have hxi : Integrable x μ := hx.integrable (by norm_num)
  have hDi : Integrable (fun ω => x ω - μ[x | m] ω) μ := hD.integrable (by norm_num)
  have h1 : μ[fun ω => ⟪Z ω, x ω - μ[x | m] ω⟫ | m] =ᵐ[μ]
      fun ω => ⟪Z ω, μ[fun ω => x ω - μ[x | m] ω | m] ω⟫ :=
    condExp_bilin_of_aestronglyMeasurable_left (m := m) (μ := μ)
      (innerSL ℝ (E := E)) hZm (integrable_inner_of_memLp hZ hD) hDi
  have h2 : μ[fun ω => x ω - μ[x | m] ω | m] =ᵐ[μ] 0 := by
    have hs := condExp_sub (m := m) hxi (integrable_condExp (m := m) (μ := μ) (f := x))
    have hcc : μ[μ[x | m] | m] = μ[x | m] :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
    filter_upwards [hs] with ω hω
    have : (fun ω => x ω - μ[x | m] ω) = x - μ[x | m] := rfl
    rw [this, hω, Pi.sub_apply, hcc]
    simp
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [h1ω, h2ω]
  simp

/-- Unconditional form of conditional centering: `E⟪Z, x - E[x|𝒢]⟫ = 0`. -/
theorem integral_inner_centered [IsFiniteMeasure μ] (hm : m ≤ m₀) {Z x : Ω → E}
    (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hx : MemLp x 2 μ) :
    ∫ ω, ⟪Z ω, x ω - μ[x | m] ω⟫ ∂μ = 0 := by
  rw [← integral_condExp hm]
  rw [integral_congr_ae (condExp_inner_centered hm hZ hZm hx)]
  simp

/-- `eq:conditional_quadratic_decomposition`. For square-integrable `x, y` with `y`
`𝒢`-measurable,
`E[‖x - y‖² | 𝒢] = ‖E[x|𝒢] - y‖² + E[‖x - E[x|𝒢]‖² | 𝒢]` almost everywhere. -/
theorem conditional_quadratic_decomposition [IsFiniteMeasure μ] (hm : m ≤ m₀) {x y : Ω → E}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hym : StronglyMeasurable[m] y) :
    μ[fun ω => ‖x ω - y ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω => ‖μ[x | m] ω - y ω‖ ^ 2 + μ[fun ω => ‖x ω - μ[x | m] ω‖ ^ 2 | m] ω := by
  set c := μ[x | m] with hcdef
  have hc : MemLp c 2 μ := hx.condExp (by norm_num)
  have hcm : AEStronglyMeasurable[m] c μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have hA : MemLp (fun ω => c ω - y ω) 2 μ := hc.sub hy
  have hAm : AEStronglyMeasurable[m] (fun ω => c ω - y ω) μ :=
    (stronglyMeasurable_condExp.sub hym).aestronglyMeasurable
  have hD : MemLp (fun ω => x ω - c ω) 2 μ := hx.sub hc
  -- pointwise expansion
  have hpt : (fun ω => ‖x ω - y ω‖ ^ 2) =
      fun ω => (‖x ω - c ω‖ ^ 2 + ‖c ω - y ω‖ ^ 2) + 2 * ⟪c ω - y ω, x ω - c ω⟫ := by
    funext ω
    have : x ω - y ω = (c ω - y ω) + (x ω - c ω) := by abel
    rw [this, norm_add_sq_real]
    ring
  have iD := integrable_norm_sq_of_memLp hD
  have iA := integrable_norm_sq_of_memLp hA
  have iI := integrable_inner_of_memLp hA hD
  rw [hpt]
  have e1 := condExp_add (m := m) (iD.add iA) (iI.const_mul 2)
  have e2 := condExp_add (m := m) iD iA
  have e3 : μ[fun ω => ‖c ω - y ω‖ ^ 2 | m] =ᵐ[μ] fun ω => ‖c ω - y ω‖ ^ 2 := by
    have hs : StronglyMeasurable[m] (fun ω => c ω - y ω) := stronglyMeasurable_condExp.sub hym
    have h2m : StronglyMeasurable[m] (fun ω => ‖c ω - y ω‖ ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable hs.norm
    rw [condExp_of_stronglyMeasurable hm h2m iA]
  have e4 : μ[fun ω => 2 * ⟪c ω - y ω, x ω - c ω⟫ | m] =ᵐ[μ] 0 := by
    have hs := condExp_smul (m := m) (μ := μ) (2 : ℝ) (fun ω => ⟪c ω - y ω, x ω - c ω⟫)
    have h0 := condExp_inner_centered hm hA hAm hx
    filter_upwards [hs, h0] with ω hsω h0ω
    have : (fun ω => 2 * ⟪c ω - y ω, x ω - c ω⟫) =
        (2 : ℝ) • (fun ω => ⟪c ω - y ω, x ω - c ω⟫) := by
      funext ω; simp [smul_eq_mul]
    rw [this, hsω, Pi.smul_apply, h0ω]
    simp
  have e1' : μ[fun ω => (‖x ω - c ω‖ ^ 2 + ‖c ω - y ω‖ ^ 2) + 2 * ⟪c ω - y ω, x ω - c ω⟫ | m]
      =ᵐ[μ] μ[(fun ω => ‖x ω - c ω‖ ^ 2) + (fun ω => ‖c ω - y ω‖ ^ 2) | m]
        + μ[fun ω => 2 * ⟪c ω - y ω, x ω - c ω⟫ | m] := e1
  filter_upwards [e1', e2, e3, e4] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  simp only [Pi.zero_apply, add_zero]
  ring

/-- `eq:conditional_variance_identity`: `E‖x - E[x|𝒢]‖² = E‖x‖² - E‖E[x|𝒢]‖²`. -/
theorem conditional_variance_identity [IsFiniteMeasure μ] (hm : m ≤ m₀) {x : Ω → E}
    (hx : MemLp x 2 μ) :
    ∫ ω, ‖x ω - μ[x | m] ω‖ ^ 2 ∂μ = ∫ ω, ‖x ω‖ ^ 2 ∂μ - ∫ ω, ‖μ[x | m] ω‖ ^ 2 ∂μ := by
  set c := μ[x | m]
  have hc : MemLp c 2 μ := hx.condExp (by norm_num)
  have hcm : AEStronglyMeasurable[m] c μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have hD : MemLp (fun ω => x ω - c ω) 2 μ := hx.sub hc
  have hpt : (fun ω => ‖x ω‖ ^ 2) =
      fun ω => (‖x ω - c ω‖ ^ 2 + ‖c ω‖ ^ 2) + 2 * ⟪c ω, x ω - c ω⟫ := by
    funext ω
    have : x ω = c ω + (x ω - c ω) := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real]
    ring
  have iD := integrable_norm_sq_of_memLp hD
  have iC := integrable_norm_sq_of_memLp hc
  have iI := integrable_inner_of_memLp hc hD
  have iDC : Integrable (fun ω => ‖x ω - c ω‖ ^ 2 + ‖c ω‖ ^ 2) μ := iD.add iC
  rw [hpt, integral_add iDC (iI.const_mul 2), integral_add iD iC, integral_const_mul,
    integral_inner_centered hm hc hcm hx]
  ring

/-- `eq:conditional_weighted_moment`. For square-integrable `X_0, …, X_T`, deterministic real
coefficients `q_t`, and square-integrable `𝒢`-measurable `y`,
`E‖∑_{t=0}^T q_t X_t - y‖² = E‖∑_{t=0}^T q_t E[X_t|𝒢] - y‖²
  + ∑_{s,t=0}^T q_s q_t E⟪X_s - E[X_s|𝒢], X_t - E[X_t|𝒢]⟫`. -/
theorem conditional_weighted_moment [IsFiniteMeasure μ] (hm : m ≤ m₀) {X : ℕ → Ω → E}
    (q : ℕ → ℝ) (T : ℕ) (hX : ∀ t ≤ T, MemLp (X t) 2 μ) {y : Ω → E} (hy : MemLp y 2 μ)
    (hym : StronglyMeasurable[m] y) :
    ∫ ω, ‖∑ t ∈ range (T + 1), q t • X t ω - y ω‖ ^ 2 ∂μ
      = ∫ ω, ‖∑ t ∈ range (T + 1), q t • μ[X t | m] ω - y ω‖ ^ 2 ∂μ
        + ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
            q s * q t * ∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ := by
  have hX' : ∀ t ∈ range (T + 1), MemLp (X t) 2 μ := fun t ht =>
    hX t (Nat.lt_succ_iff.mp (mem_range.mp ht))
  set A : Ω → E := fun ω => ∑ t ∈ range (T + 1), q t • μ[X t | m] ω - y ω with hAdef
  set D : ℕ → Ω → E := fun t ω => X t ω - μ[X t | m] ω with hDdef
  set B : Ω → E := fun ω => ∑ t ∈ range (T + 1), q t • D t ω with hBdef
  have hD : ∀ t ∈ range (T + 1), MemLp (D t) 2 μ := fun t ht =>
    (hX' t ht).sub ((hX' t ht).condExp (by norm_num))
  have hA : MemLp A 2 μ := by
    refine MemLp.sub ?_ hy
    exact memLp_finsetSum (range (T + 1)) (f := fun t ω => q t • μ[X t | m] ω)
      (fun t ht => ((hX' t ht).condExp (m := m) (by norm_num)).const_smul (q t))
  have hAm : AEStronglyMeasurable[m] A μ := by
    have hs : StronglyMeasurable[m] (fun ω => ∑ t ∈ range (T + 1), q t • μ[X t | m] ω) :=
      Finset.stronglyMeasurable_fun_sum (f := fun t ω => q t • μ[X t | m] ω) _
        fun t _ => (stronglyMeasurable_condExp (m := m)).const_smul (q t)
    exact (hs.sub hym).aestronglyMeasurable
  have hB : MemLp B 2 μ :=
    memLp_finsetSum (range (T + 1)) (f := fun t ω => q t • D t ω)
      (fun t ht => (hD t ht).const_smul (q t))
  have hsplit : (fun ω => ‖∑ t ∈ range (T + 1), q t • X t ω - y ω‖ ^ 2) =
      fun ω => (‖A ω‖ ^ 2 + ‖B ω‖ ^ 2) + 2 * ⟪A ω, B ω⟫ := by
    funext ω
    have : ∑ t ∈ range (T + 1), q t • X t ω - y ω = A ω + B ω := by
      simp only [hAdef, hBdef, hDdef, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [this, norm_add_sq_real]
    ring
  have iA := integrable_norm_sq_of_memLp hA
  have iB := integrable_norm_sq_of_memLp hB
  have iAB := integrable_inner_of_memLp hA hB
  -- cross term vanishes
  have hcross : ∫ ω, ⟪A ω, B ω⟫ ∂μ = 0 := by
    have : (fun ω => ⟪A ω, B ω⟫) = fun ω => ∑ t ∈ range (T + 1), q t * ⟪A ω, D t ω⟫ := by
      funext ω
      simp only [hBdef, inner_sum, real_inner_smul_right]
    rw [this, integral_finsetSum _ fun t ht => (integrable_inner_of_memLp hA (hD t ht)).const_mul _]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [integral_const_mul, integral_inner_centered hm hA hAm (hX' t ht), mul_zero]
  -- the fluctuation term expands into covariances
  have hBB : ∫ ω, ‖B ω‖ ^ 2 ∂μ = ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
      q s * q t * ∫ ω, ⟪D s ω, D t ω⟫ ∂μ := by
    have : (fun ω => ‖B ω‖ ^ 2) = fun ω => ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
        q s * q t * ⟪D s ω, D t ω⟫ := by
      funext ω
      rw [← real_inner_self_eq_norm_sq]
      simp only [hBdef, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [real_inner_comm (D s ω) (D t ω)]
      ring
    rw [this, integral_finsetSum _ fun s hs => integrable_finsetSum _ fun t ht =>
      (integrable_inner_of_memLp (hD s hs) (hD t ht)).const_mul _]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [integral_finsetSum _ fun t ht => (integrable_inner_of_memLp (hD s hs) (hD t ht)).const_mul _]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [integral_const_mul]
  have iAB' : Integrable (fun ω => ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2) μ := iA.add iB
  rw [hsplit, integral_add iAB' (iAB.const_mul 2), integral_add iA iB, integral_const_mul,
    hcross, hBB]
  simp [hAdef, hDdef]

/-- `lem:conditional_second_moments`, both displays. -/
theorem conditional_second_moments [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    (∀ x y : Ω → E, MemLp x 2 μ → MemLp y 2 μ → StronglyMeasurable[m] y →
      μ[fun ω => ‖x ω - y ω‖ ^ 2 | m] =ᵐ[μ]
        fun ω => ‖μ[x | m] ω - y ω‖ ^ 2 + μ[fun ω => ‖x ω - μ[x | m] ω‖ ^ 2 | m] ω) ∧
    (∀ (X : ℕ → Ω → E) (q : ℕ → ℝ) (T : ℕ) (y : Ω → E), (∀ t ≤ T, MemLp (X t) 2 μ) →
      MemLp y 2 μ → StronglyMeasurable[m] y →
      ∫ ω, ‖∑ t ∈ range (T + 1), q t • X t ω - y ω‖ ^ 2 ∂μ
        = ∫ ω, ‖∑ t ∈ range (T + 1), q t • μ[X t | m] ω - y ω‖ ^ 2 ∂μ
          + ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
              q s * q t * ∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ) :=
  ⟨fun _ _ hx hy hym => conditional_quadratic_decomposition hm hx hy hym,
   fun _ q T _ hX hy hym => conditional_weighted_moment hm q T hX hy hym⟩

end

end EMA
