/-
Stochastic historical geometry (appendix C, `thm:explicit_history`: `eq:geometry_noise_lower`,
`eq:explicit_history`, `eq:geometry_fluctuation_bound`, `eq:history_mean_noise`,
`eq:explicit_history_upper`, `eq:history_minibatch_explicit`) for a general deterministic
schedule `β : ℕ → ℝ` with `β_t ∈ (0, 1)`.
-/
import EMA.Tracking.Fluctuations
import EMA.Geometry.HistoryInputs
import EMA.Auxiliary.Minibatch

namespace EMA

open MeasureTheory Finset Real
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-! ### Pathwise kernel identity -/

section Pathwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `w̃_t - w_t = ∑_{s<t} β_{s:t} (α_s u_s)`. -/
lemma lag_online_eq_smul (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    lag β (online w₀ α u) t = ∑ i ∈ range t, retProd β i t • (α i • u i) := by
  rw [lag_online_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm]

/-- Pathwise trace form of `eq:geometry_kernel` (any real inner product space, `β_t ≠ 0`):
`2 c_T = ∑_{i,j<T} (K_T)_{ij} ⟪α_i u_i, α_j u_j⟫`. -/
theorem two_histMin_kernel {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * ⟪α i • u i, α j • u j⟫ := by
  rw [kernel_quadratic_vec hβ, compression_potential hβ, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [lag_online_eq_smul]
  unfold lagWeight
  ring

end Pathwise

/-! ### Expectations -/

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The kernel form `Q(a)(ω) = ∑_{i,j<T} (K_T)_{ij} ⟪a_i ω, a_j ω⟫`. -/
def kernelForm (β : ℕ → ℝ) (T : ℕ) (a : ℕ → Ω → E) (ω : Ω) : ℝ :=
  ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * ⟪a i ω, a j ω⟫

omit [CompleteSpace E] in
lemma integrable_kernelForm (β : ℕ → ℝ) (T : ℕ) {a : ℕ → Ω → E} (ha : ∀ i, MemLp (a i) 2 μ) :
    Integrable (kernelForm β T a) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_inner_of_memLp (ha i) (ha j)).const_mul _

omit [CompleteSpace E] in
lemma integral_kernelForm (β : ℕ → ℝ) (T : ℕ) {a : ℕ → Ω → E} (ha : ∀ i, MemLp (a i) 2 μ) :
    ∫ ω, kernelForm β T a ω ∂μ
      = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * ∫ ω, ⟪a i ω, a j ω⟫ ∂μ := by
  unfold kernelForm
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_inner_of_memLp (ha i) (ha j)).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_inner_of_memLp (ha i) (ha j)).const_mul _]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

omit [CompleteSpace E] in
lemma kernelForm_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1) (T : ℕ)
    (a : ℕ → Ω → E) (ω : Ω) :
    0 ≤ kernelForm β T a ω :=
  kernel_form_nonneg hβ0 hβ1 (fun i => a i ω) T

omit [CompleteSpace E] in
/-- Minkowski inequality for the `L²(Ω)`-kernel seminorm `(E ∑ (K_T)_{ij} ⟪a_i, a_j⟫)^{1/2}`
(`0 < β_t ≤ 1`): the first inequality of `eq:history_mean_noise`. -/
theorem kernel_minkowski_L2 [IsFiniteMeasure μ] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t ≤ 1) (T : ℕ) {a b : ℕ → Ω → E} (ha : ∀ i, MemLp (a i) 2 μ)
    (hb : ∀ i, MemLp (b i) 2 μ) :
    √(∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ)
      ≤ √(∫ ω, kernelForm β T a ω ∂μ) + √(∫ ω, kernelForm β T b ω ∂μ) := by
  have hab : ∀ i, MemLp (fun ω => a i ω + b i ω) 2 μ := fun i => (ha i).add (hb i)
  set X : Ω → ℝ := fun ω => √(kernelForm β T a ω) with hX
  set Y : Ω → ℝ := fun ω => √(kernelForm β T b ω) with hY
  have iA := integrable_kernelForm β T ha (μ := μ)
  have iB := integrable_kernelForm β T hb (μ := μ)
  have iAB := integrable_kernelForm β T hab (μ := μ)
  have hXL : MemLp X 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_sqrt.comp_aestronglyMeasurable iA.aestronglyMeasurable)).2 ?_
    refine iA.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [Real.sq_sqrt (kernelForm_nonneg hβ0 hβ1 T a ω)]
  have hYL : MemLp Y 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_sqrt.comp_aestronglyMeasurable iB.aestronglyMeasurable)).2 ?_
    refine iB.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [Real.sq_sqrt (kernelForm_nonneg hβ0 hβ1 T b ω)]
  have iXY : Integrable (fun ω => X ω * Y ω) μ := by
    have := integrable_inner_of_memLp hXL hYL
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hpt : ∀ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω
      ≤ kernelForm β T a ω + kernelForm β T b ω + 2 * (X ω * Y ω) := by
    intro ω
    have h : √(kernelForm β T (fun i ω => a i ω + b i ω) ω)
        ≤ √(kernelForm β T a ω) + √(kernelForm β T b ω) :=
      kernel_minkowski hβ0 hβ1 (fun i => a i ω) (fun i => b i ω) T
    have h0 := kernelForm_nonneg hβ0 hβ1 T (fun i ω => a i ω + b i ω) ω
    have hA0 := kernelForm_nonneg hβ0 hβ1 T a ω
    have hB0 := kernelForm_nonneg hβ0 hβ1 T b ω
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt h0] at hsq
    have e : (√(kernelForm β T a ω) + √(kernelForm β T b ω)) ^ 2
        = kernelForm β T a ω + kernelForm β T b ω + 2 * (X ω * Y ω) := by
      rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; simp only [hX, hY]; ring
    exact le_of_le_of_eq hsq e
  have hint : ∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ
      ≤ ∫ ω, (kernelForm β T a ω + kernelForm β T b ω + 2 * (X ω * Y ω)) ∂μ :=
    integral_mono iAB ((iA.add iB).add (iXY.const_mul 2)) hpt
  have iAB' : Integrable (fun ω => kernelForm β T a ω + kernelForm β T b ω) μ := iA.add iB
  rw [integral_add iAB' (iXY.const_mul 2), integral_add iA iB, integral_const_mul] at hint
  have hCS : ∫ ω, X ω * Y ω ∂μ ≤ √(∫ ω, kernelForm β T a ω ∂μ) * √(∫ ω, kernelForm β T b ω ∂μ) := by
    have h := integral_inner_le_sqrt hXL hYL
    have e1 : ∫ ω, ⟪X ω, Y ω⟫ ∂μ = ∫ ω, X ω * Y ω ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp [RCLike.inner_apply, mul_comm])
    have e2 : ∫ ω, ‖X ω‖ ^ 2 ∂μ = ∫ ω, kernelForm β T a ω ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp [hX, Real.sq_sqrt (kernelForm_nonneg hβ0 hβ1 T a ω)])
    have e3 : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = ∫ ω, kernelForm β T b ω ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp [hY, Real.sq_sqrt (kernelForm_nonneg hβ0 hβ1 T b ω)])
    rwa [e1, e2, e3] at h
  have hA0 : 0 ≤ ∫ ω, kernelForm β T a ω ∂μ :=
    integral_nonneg fun ω => kernelForm_nonneg hβ0 hβ1 T a ω
  have hB0 : 0 ≤ ∫ ω, kernelForm β T b ω ∂μ :=
    integral_nonneg fun ω => kernelForm_nonneg hβ0 hβ1 T b ω
  rw [Real.sqrt_le_left (by positivity)]
  have e : (√(∫ ω, kernelForm β T a ω ∂μ) + √(∫ ω, kernelForm β T b ω ∂μ)) ^ 2
      = ∫ ω, kernelForm β T a ω ∂μ + ∫ ω, kernelForm β T b ω ∂μ
        + 2 * (√(∫ ω, kernelForm β T a ω ∂μ) * √(∫ ω, kernelForm β T b ω ∂μ)) := by
    rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
  rw [e]
  linarith

/-- Conditional Pythagoras for one step: for `m`-measurable square-integrable `Z`,
`E‖Z + c x‖² = E‖Z + c E[x|m]‖² + c² E‖x - E[x|m]‖²`. -/
theorem integral_norm_add_centered [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Z x : Ω → E} (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hx : MemLp x 2 μ)
    (c : ℝ) :
    ∫ ω, ‖Z ω + c • x ω‖ ^ 2 ∂μ
      = ∫ ω, ‖Z ω + c • μ[x | m] ω‖ ^ 2 ∂μ + c ^ 2 * ∫ ω, ‖x ω - μ[x | m] ω‖ ^ 2 ∂μ := by
  have hc : MemLp (μ[x | m]) 2 μ := hx.condExp (by norm_num)
  have hcm : AEStronglyMeasurable[m] (μ[x | m]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  set Z' : Ω → E := fun ω => Z ω + c • μ[x | m] ω with hZ'
  have hZ'L : MemLp Z' 2 μ := hZ.add (hc.const_smul c)
  have hZ'm : AEStronglyMeasurable[m] Z' μ := hZm.add (hcm.const_smul c)
  have hD : MemLp (fun ω => x ω - μ[x | m] ω) 2 μ := hx.sub hc
  have hpt : (fun ω => ‖Z ω + c • x ω‖ ^ 2) =
      fun ω => (‖Z' ω‖ ^ 2 + c ^ 2 * ‖x ω - μ[x | m] ω‖ ^ 2)
        + (2 * c) * ⟪Z' ω, x ω - μ[x | m] ω⟫ := by
    funext ω
    have : Z ω + c • x ω = Z' ω + c • (x ω - μ[x | m] ω) := by
      simp only [hZ', smul_sub]; abel
    rw [this, norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have i1 := integrable_norm_sq_of_memLp hZ'L
  have i2 := (integrable_norm_sq_of_memLp hD).const_mul (c ^ 2)
  have i3 := (integrable_inner_of_memLp hZ'L hD).const_mul (2 * c)
  have i12 : Integrable (fun ω => ‖Z' ω‖ ^ 2 + c ^ 2 * ‖x ω - μ[x | m] ω‖ ^ 2) μ := i1.add i2
  rw [hpt, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_inner_centered hm hZ'L hZ'm hx]
  simp [hZ']

/-! ### The stochastic setting -/

/-- `w̃_t - w_t = ∑_{s<t} α_s β_{s:t} u_s` as a random variable. -/
def lagR (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  ∑ s ∈ range t, (α s * retProd β s t) • u s ω

omit [CompleteSpace E] in
lemma lag_eq_lagR (β : ℕ → ℝ) (w₀ : Ω → E) (α : ℕ → ℝ) (u : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    lag β (online (w₀ ω) α fun s => u s ω) t = lagR β α u t ω :=
  lag_online_eq β (w₀ ω) α (fun s => u s ω) t

omit [CompleteSpace E] in
lemma stronglyMeasurable_lagR (ℱ : Filtration ℕ m₀) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (β : ℕ → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (lagR β α u t) := by
  unfold lagR
  refine Finset.stronglyMeasurable_fun_sum _ fun s hs => ?_
  exact ((hadapt s).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hs)))).const_smul _

omit [CompleteSpace E] in
lemma memLp_lagR {u : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ) (β : ℕ → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    MemLp (lagR β α u t) 2 μ := by
  unfold lagR
  exact memLp_finsetSum _ fun s _ => (hu s).const_smul _

omit [CompleteSpace E] in
/-- Pathwise: `2 c_T = ∑_{t<T} (1 - β_t) β_{t:T} ‖e_t + α_t u_t‖²` (`β_t ≠ 0`). -/
lemma two_histMin_lag_step {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      = ∑ t ∈ range T, (1 - β t) * retProd β t T * ‖lag β (online w₀ α u) t + α t • u t‖ ^ 2 := by
  rw [compression_potential hβ, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [lag_online_succ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    retProd_succ_left β (mem_range.mp ht)]
  have hbt : β t ≠ 0 := hβ t
  calc 2 * ((1 - β t) / (2 * β t) * retProd β (t + 1) T
        * (β t ^ 2 * ‖lag β (online w₀ α u) t + α t • u t‖ ^ 2))
      = (1 - β t) * (β t * retProd β (t + 1) T) * ‖lag β (online w₀ α u) t + α t • u t‖ ^ 2
          * (β t / β t) := by ring
    _ = (1 - β t) * (β t * retProd β (t + 1) T) * ‖lag β (online w₀ α u) t + α t • u t‖ ^ 2 := by
        rw [div_self hbt, mul_one]

omit [CompleteSpace E] in
/-- Pathwise kernel identity for the random history. -/
lemma two_cT_eq_kernelForm {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ)
    (u : ℕ → Ω → E) (T : ℕ) (ω : Ω) :
    2 * histMin β (online (w₀ ω) α fun t => u t ω) T
      = kernelForm β T (fun i ω => α i • u i ω) ω :=
  two_histMin_kernel hβ (w₀ ω) α (fun t => u t ω) T

omit [CompleteSpace E] in
lemma integrable_cT [IsFiniteMeasure μ] {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ)
    {u : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    Integrable (fun ω => histMin β (online (w₀ ω) α fun t => u t ω) T) μ := by
  have h := (integrable_kernelForm β T (a := fun i ω => α i • u i ω)
    (fun i => (hu i).const_smul (α i)) (μ := μ)).const_mul (1 / 2 : ℝ)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  have := two_cT_eq_kernelForm hβ w₀ α u T ω
  show 1 / 2 * kernelForm β T (fun i ω => α i • u i ω) ω = _
  linarith

/-- Trace form of the expected matrix identity:
`2 E c_T = ∑_{t<T} (1 - β_t) β_{t:T} (E‖e_t + α_t E[u_t|𝓕_t]‖² + α_t² E‖u_t - E[u_t|𝓕_t]‖²)`. -/
theorem expected_histMin_conditional [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ}
    (hβ : ∀ t, β t ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    2 * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      = ∑ t ∈ range T, (1 - β t) * retProd β t T *
          (∫ ω, ‖lag β (online (w₀ ω) α fun s => u s ω) t + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ
            + α t ^ 2 * ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ) := by
  have hL : ∀ t, MemLp (lagR β α u t) 2 μ := memLp_lagR hu β α
  have hstep : ∀ t, ∫ ω, ‖lagR β α u t ω + α t • u t ω‖ ^ 2 ∂μ
      = ∫ ω, ‖lagR β α u t ω + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ
        + α t ^ 2 * ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ := fun t =>
    integral_norm_add_centered (ℱ.le t) (hL t)
      (stronglyMeasurable_lagR ℱ hadapt β α t).aestronglyMeasurable (hu t) (α t)
  have hint : ∀ t, Integrable
      (fun ω => (1 - β t) * retProd β t T * ‖lagR β α u t ω + α t • u t ω‖ ^ 2) μ :=
    fun t => (integrable_norm_sq_of_memLp ((hL t).add ((hu t).const_smul (α t)))).const_mul _
  have hpt : (fun ω => 2 * histMin β (online (w₀ ω) α fun t => u t ω) T) = fun ω =>
      ∑ t ∈ range T, (1 - β t) * retProd β t T * ‖lagR β α u t ω + α t • u t ω‖ ^ 2 := by
    funext ω
    rw [two_histMin_lag_step hβ]
    simp only [lag_eq_lagR]
  rw [← integral_const_mul, hpt, integral_finsetSum _ fun t _ => hint t]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, hstep t]
  simp only [lag_eq_lagR]

omit [CompleteSpace E] in
private lemma integrable_inner_direction_sq {f : Ω → E} (hf : MemLp f 2 μ) (v : E) :
    Integrable (fun ω => inner ℝ v (f ω) ^ 2) μ := by
  have h : MemLp (fun ω => inner ℝ v (f ω)) 2 μ :=
    hf.continuousLinearMap_comp (innerSL ℝ (E := E) v)
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_memLp h

/-- Directional conditional Pythagoras, retaining the conditional mean of the
original vector-valued update. -/
theorem integral_direction_add_centered [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Z x : Ω → E} (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hx : MemLp x 2 μ)
    (c : ℝ) (v : E) :
    ∫ ω, inner ℝ v (Z ω + c • x ω) ^ 2 ∂μ
      = ∫ ω, inner ℝ v (Z ω + c • μ[x | m] ω) ^ 2 ∂μ
        + c ^ 2 * ∫ ω, inner ℝ v (x ω - μ[x | m] ω) ^ 2 ∂μ := by
  have hc : MemLp (μ[x | m]) 2 μ := hx.condExp (by norm_num)
  have hcm : AEStronglyMeasurable[m] (μ[x | m]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  let A : Ω → E := fun ω => Z ω + c • μ[x | m] ω
  let D : Ω → E := fun ω => x ω - μ[x | m] ω
  have hA : MemLp A 2 μ := hZ.add (hc.const_smul c)
  have hAm : AEStronglyMeasurable[m] A μ := hZm.add (hcm.const_smul c)
  have hD : MemLp D 2 μ := hx.sub hc
  have hR : MemLp (fun ω => outer v (A ω)) 2 μ := hA.continuousLinearMap_comp (outer v)
  have hRm : AEStronglyMeasurable[m] (fun ω => outer v (A ω)) μ :=
    (outer v).continuous.comp_aestronglyMeasurable hAm
  have hcross : ∫ ω, inner ℝ v (A ω) * inner ℝ v (D ω) ∂μ = 0 := by
    have h := integral_inner_centered hm hR hRm hx (μ := μ)
    change (∫ ω, inner ℝ (outer v (A ω)) (D ω) ∂μ) = 0 at h
    simpa only [outer_apply, real_inner_smul_left] using h
  have i1 := integrable_inner_direction_sq hA v
  have i2 := (integrable_inner_direction_sq hD v).const_mul (c ^ 2)
  have i3 : Integrable (fun ω => (2 * c) * (inner ℝ v (A ω) * inner ℝ v (D ω))) μ := by
    have h := (integrable_inner_of_memLp hR hD).const_mul (2 * c)
    simpa only [outer_apply, real_inner_smul_left] using h
  have hpt : (fun ω => inner ℝ v (Z ω + c • x ω) ^ 2) = fun ω =>
      (inner ℝ v (A ω) ^ 2 + c ^ 2 * inner ℝ v (D ω) ^ 2)
        + (2 * c) * (inner ℝ v (A ω) * inner ℝ v (D ω)) := by
    funext ω
    have he : Z ω + c • x ω = A ω + c • D ω := by
      simp only [A, D, smul_sub]; abel
    rw [he, inner_add_right, real_inner_smul_right]
    ring
  have hsplit₁ :
      (∫ ω, (inner ℝ v (A ω) ^ 2 + c ^ 2 * inner ℝ v (D ω) ^ 2)
        + (2 * c) * (inner ℝ v (A ω) * inner ℝ v (D ω)) ∂μ) =
        (∫ ω, inner ℝ v (A ω) ^ 2 + c ^ 2 * inner ℝ v (D ω) ^ 2 ∂μ) +
        (∫ ω, (2 * c) * (inner ℝ v (A ω) * inner ℝ v (D ω)) ∂μ) :=
    integral_add (i1.add i2) i3
  have hsplit₂ :
      (∫ ω, inner ℝ v (A ω) ^ 2 + c ^ 2 * inner ℝ v (D ω) ^ 2 ∂μ) =
        (∫ ω, inner ℝ v (A ω) ^ 2 ∂μ) +
        (∫ ω, c ^ 2 * inner ℝ v (D ω) ^ 2 ∂μ) :=
    integral_add i1 i2
  rw [hpt, hsplit₁, hsplit₂]
  simp only [integral_const_mul, hcross, mul_zero, add_zero] <;> rfl

omit [CompleteSpace E] in
/-- Directional pathwise form of the covariance recursion (C.23). -/
theorem inner_histCov_lag_step {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E)
    (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (histCov β (online w₀ α u) T v)
      = ∑ t ∈ range T, (1 - β t) * retProd β t T *
          inner ℝ v (lag β (online w₀ α u) t + α t • u t) ^ 2 := by
  rw [inner_histCov_lag hβ]
  refine sum_congr rfl fun t ht => ?_
  rw [lag_online_succ, real_inner_smul_right, retProd_succ_left β (mem_range.mp ht)]
  unfold lagWeight
  field_simp [hβ t] <;> ring

/-- C.23 in every direction: the expected covariance is the sum of the
predictable outer-product term and the conditional innovation covariance term.
The latter is written as an integrated squared residual (tower property). -/
theorem expected_histCov_conditional_direction [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ}
    (hβ : ∀ t, β t ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ)
    (T : ℕ) (v : E) :
    ∫ ω, inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v) ∂μ
      = ∑ t ∈ range T, (1 - β t) * retProd β t T *
          (∫ ω, inner ℝ v (lagR β α u t ω + α t • μ[u t | ℱ t] ω) ^ 2 ∂μ
            + α t ^ 2 * ∫ ω, inner ℝ v (u t ω - μ[u t | ℱ t] ω) ^ 2 ∂μ) := by
  have hL : ∀ t, MemLp (lagR β α u t) 2 μ := memLp_lagR hu β α
  have hint : ∀ t, Integrable (fun ω => (1 - β t) * retProd β t T *
      inner ℝ v (lagR β α u t ω + α t • u t ω) ^ 2) μ := fun t =>
    (integrable_inner_direction_sq ((hL t).add ((hu t).const_smul (α t))) v).const_mul _
  have hpt : (fun ω => inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v)) =
      fun ω => ∑ t ∈ range T, (1 - β t) * retProd β t T *
        inner ℝ v (lagR β α u t ω + α t • u t ω) ^ 2 := by
    funext ω
    rw [inner_histCov_lag_step hβ]
    simp only [lag_eq_lagR]
  rw [hpt, integral_finsetSum _ fun t _ => hint t]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, integral_direction_add_centered (ℱ.le t) (hL t)
    (stronglyMeasurable_lagR ℱ hadapt β α t).aestronglyMeasurable (hu t) (α t) v]

/-- C.14, Loewner lower bound in quadratic-form form, for every direction. -/
theorem expected_histCov_noise_lower [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ}
    (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (w₀ : Ω → E) (α : ℕ → ℝ)
    {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) (v : E) :
    ∑ t ∈ range T, (1 - β t) * retProd β t T *
        (α t ^ 2 * ∫ ω, inner ℝ v (u t ω - μ[u t | ℱ t] ω) ^ 2 ∂μ)
      ≤ ∫ ω, inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v) ∂μ := by
  rw [expected_histCov_conditional_direction ℱ (fun t => (hβ0 t).ne') w₀ α hadapt hu T v]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sub_nonneg.mpr (hβ1 t).le) (retProd_nonneg (fun k => (hβ0 k).le) t T))
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- C.14 equality criterion: in finite dimension equality in all directions
holds exactly when every predictable lag is cancelled almost surely. -/
theorem expected_histCov_noise_eq_iff [IsFiniteMeasure μ] [FiniteDimensional ℝ E]
    (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    (∀ v : E, (∫ ω, inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v) ∂μ)
      = ∑ t ∈ range T, (1 - β t) * retProd β t T *
          (α t ^ 2 * ∫ ω, inner ℝ v (u t ω - μ[u t | ℱ t] ω) ^ 2 ∂μ)) ↔
      ∀ t < T, ∀ᵐ ω ∂μ, lagR β α u t ω + α t • μ[u t | ℱ t] ω = 0 := by
  let A : ℕ → Ω → E := fun t ω => lagR β α u t ω + α t • μ[u t | ℱ t] ω
  let c : ℕ → ℝ := fun t => (1 - β t) * retProd β t T
  let B : ℕ → E → ℝ := fun t v => α t ^ 2 * ∫ ω, inner ℝ v (u t ω - μ[u t | ℱ t] ω) ^ 2 ∂μ
  have hc : ∀ t, 0 < c t := fun t => mul_pos (sub_pos.mpr (hβ1 t)) (retProd_pos hβ0 t T)
  have hA : ∀ t, MemLp (A t) 2 μ := fun t =>
    (memLp_lagR hu β α t).add (((hu t).condExp (by norm_num)).const_smul (α t))
  have hsplit : ∀ v : E, (∫ ω, inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v) ∂μ)
      = (∑ t ∈ range T, c t * ∫ ω, inner ℝ v (A t ω) ^ 2 ∂μ)
        + ∑ t ∈ range T, c t * B t v := by
    intro v
    have h := expected_histCov_conditional_direction ℱ (fun t => (hβ0 t).ne') w₀ α hadapt hu T v
    change (∫ ω, inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v) ∂μ)
      = ∑ t ∈ range T, c t * ((∫ ω, inner ℝ v (A t ω) ^ 2 ∂μ) + B t v) at h
    simpa only [mul_add, sum_add_distrib] using h
  change (∀ v : E, (∫ ω, inner ℝ v (histCov β (online (w₀ ω) α fun t => u t ω) T v) ∂μ)
    = ∑ t ∈ range T, c t * B t v) ↔ ∀ t < T, ∀ᵐ ω ∂μ, A t ω = 0
  constructor
  · intro he t ht
    have hz : ∀ v : E, ∫ ω, inner ℝ v (A t ω) ^ 2 ∂μ = 0 := by
      intro v
      have hsum : ∑ s ∈ range T, c s * ∫ ω, inner ℝ v (A s ω) ^ 2 ∂μ = 0 := by
        have h := hsplit v
        rw [he v] at h
        linarith
      have hnn : ∀ s ∈ range T, 0 ≤ c s * ∫ ω, inner ℝ v (A s ω) ^ 2 ∂μ :=
        fun s _ => mul_nonneg (hc s).le (integral_nonneg fun _ => sq_nonneg _)
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum t (mem_range.mpr ht))).resolve_left
        (hc t).ne'
    let b := stdOrthonormalBasis ℝ E
    have hb : ∀ i, ∀ᵐ ω ∂μ, inner ℝ (b i) (A t ω) ^ 2 = 0 := fun i =>
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (integrable_inner_direction_sq (hA t) (b i))).mp (hz (b i))
    filter_upwards [ae_all_iff.2 hb] with ω hω
    have hn : ‖A t ω‖ ^ 2 = 0 := by
      rw [← b.sum_sq_inner_right (A t ω)]
      exact sum_eq_zero fun i _ => hω i
    exact norm_eq_zero.mp ((pow_eq_zero_iff (n := 2) two_ne_zero).mp hn)
  · intro he v
    rw [hsplit v]
    have hsum : ∑ t ∈ range T, c t * ∫ ω, inner ℝ v (A t ω) ^ 2 ∂μ = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have hi : ∫ ω, inner ℝ v (A t ω) ^ 2 ∂μ = 0 := by
        apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (integrable_inner_direction_sq (hA t) v)).2
        filter_upwards [he t (mem_range.mp ht)] with ω hω
        simp [hω]
      rw [hi, mul_zero]
    rw [hsum, zero_add]

/-- `eq:geometry_noise_lower` in trace form and `eq:explicit_history`:
if `E tr Cov(u_t | 𝓕_t) ≥ ς_t²`, then `½ ∑_{t<T} α_t² (1 - β_t) β_{t:T} ς_t² ≤ E c_T`. -/
theorem explicit_history_lower [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ}
    (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ)
    (ς : ℕ → ℝ)
    (hς : ∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) (T : ℕ) :
    (1 / 2 : ℝ) * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ς t ^ 2
      ≤ ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ := by
  have h := expected_histMin_conditional ℱ (fun t => (hβ0 t).ne') w₀ α hadapt hu T
  have hvar : ∀ t, ς t ^ 2 ≤ ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ := fun t => by
    rw [← integral_condExp (ℱ.le t)]; exact hς t
  have hsum : ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ς t ^ 2
      ≤ ∑ t ∈ range T, (1 - β t) * retProd β t T *
          (∫ ω, ‖lag β (online (w₀ ω) α fun s => u s ω) t + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ
            + α t ^ 2 * ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ) := by
    refine sum_le_sum fun t _ => ?_
    have h1 : 0 ≤ ∫ ω, ‖lag β (online (w₀ ω) α fun s => u s ω) t + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hc : 0 ≤ (1 - β t) * retProd β t T :=
      mul_nonneg (sub_nonneg.mpr (hβ1 t).le) (retProd_nonneg (fun k => (hβ0 k).le) t T)
    have := mul_le_mul_of_nonneg_left (hvar t) (mul_nonneg hc (sq_nonneg (α t)))
    nlinarith
  linarith

/-- Bounded updates: `E‖u_t - E[u_t|𝓕_t]‖² ≤ G² - E‖E[u_t|𝓕_t]‖²`. -/
lemma integral_fluct_le_bound [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {u : ℕ → Ω → E}
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (t : ℕ) :
    ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ := by
  rw [conditional_variance_identity (ℱ.le t) (hu t)]
  have h2 : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
    have : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ ∫ _ω, G ^ 2 ∂μ := by
      refine integral_mono_ae (integrable_norm_sq_of_memLp (hu t)) (integrable_const _) ?_
      filter_upwards [hG t] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    simpa using this
  linarith

/-- `eq:geometry_fluctuation_bound` and `eq:history_mean_noise` from an integrated variance bound
`E‖u_t - E[u_t|𝓕_t]‖² ≤ v_t` (deterministic `v_t`; nonnegative steps `α_t ≥ 0`). -/
theorem history_mean_noise_of_variance [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ}
    (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (w₀ : Ω → E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t)
    {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (v : ℕ → ℝ)
    (hv : ∀ t, ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ v t) (T : ℕ) :
    ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      ≤ 1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
            * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
          + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
            * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (v t))) ^ 2 := by
  set m : ℕ → Ω → E := fun t => μ[u t | ℱ t] with hm
  have hmL : ∀ t, MemLp (m t) 2 μ := fun t => (hu t).condExp (by norm_num)
  set a : ℕ → Ω → E := fun i ω => α i • m i ω with ha_def
  set b : ℕ → Ω → E := fun i ω => α i • fluct ℱ μ u i ω with hb_def
  have ha : ∀ i, MemLp (a i) 2 μ := fun i => (hmL i).const_smul (α i)
  have hb : ∀ i, MemLp (b i) 2 μ := fun i => (memLp_fluct ℱ hu i).const_smul (α i)
  have hab : (fun i ω => a i ω + b i ω) = fun i ω => α i • u i ω := by
    funext i ω
    simp only [ha_def, hb_def, fluct, hm, ← smul_add, add_sub_cancel]
  have hK : ∀ i j, 0 ≤ histKernel β T i j :=
    histKernel_nonneg (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) T
  have h2c : 2 * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      = ∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ := by
    rw [← integral_const_mul, hab]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      two_cT_eq_kernelForm (fun t => (hβ0 t).ne') w₀ α u T ω)
  have hmink := kernel_minkowski_L2 hβ0 (fun t => (hβ1 t).le) T ha hb (μ := μ)
  set S1 := ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
    * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ) with hS1
  have hA : ∫ ω, kernelForm β T a ω ∂μ ≤ S1 := by
    rw [integral_kernelForm β T ha]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have e : ∫ ω, ⟪a i ω, a j ω⟫ ∂μ = α i * α j * ∫ ω, ⟪m i ω, m j ω⟫ ∂μ := by
      simp only [ha_def, real_inner_smul_left, real_inner_smul_right]
      rw [integral_const_mul, integral_const_mul]; ring
    rw [e]
    have hcs := integral_inner_le_sqrt (hmL i) (hmL j) (μ := μ)
    have h0 : 0 ≤ histKernel β T i j * (α i * α j) :=
      mul_nonneg (hK i j) (mul_nonneg (hα i) (hα j))
    have := mul_le_mul_of_nonneg_left hcs h0
    simp only [hm] at this ⊢
    nlinarith [this]
  set S2 := ∑ t ∈ range T, α t ^ 2 * histKernel β T t t
    * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (v t) with hS2
  have hB : ∫ ω, kernelForm β T b ω ∂μ ≤ S2 := by
    rw [integral_kernelForm β T hb]
    refine sum_le_sum fun i hi => ?_
    have hinner : ∀ j, ∫ ω, ⟪b i ω, b j ω⟫ ∂μ
        = α i * α j * ∫ ω, ⟪fluct ℱ μ u i ω, fluct ℱ μ u j ω⟫ ∂μ := by
      intro j
      simp only [hb_def, real_inner_smul_left, real_inner_smul_right]
      rw [integral_const_mul, integral_const_mul]; ring
    rw [sum_eq_single i]
    · rw [hinner i]
      simp_rw [real_inner_self_eq_norm_sq]
      have hvar : ∫ ω, ‖fluct ℱ μ u i ω‖ ^ 2 ∂μ
          ≤ min (G ^ 2 - ∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) (v i) :=
        le_min (integral_fluct_le_bound ℱ hu hG i) (hv i)
      have h0 : 0 ≤ histKernel β T i i * (α i * α i) := mul_nonneg (hK i i) (mul_self_nonneg _)
      have := mul_le_mul_of_nonneg_left hvar h0
      nlinarith [this]
    · intro j _ hji
      rw [hinner j]
      have horth : ∫ ω, ⟪fluct ℱ μ u i ω, fluct ℱ μ u j ω⟫ ∂μ = 0 := by
        rcases lt_or_gt_of_ne (Ne.symm hji) with h | h
        · exact integral_inner_fluct_eq_zero ℱ hadapt hu h
        · rw [← integral_inner_fluct_eq_zero ℱ hadapt hu h]
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
      rw [horth]; ring
    · intro h; exact absurd hi h
  have hQ0 : 0 ≤ ∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ :=
    integral_nonneg fun ω => kernelForm_nonneg hβ0 (fun t => (hβ1 t).le) T _ ω
  have hfin : √(∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ) ≤ √S1 + √S2 :=
    hmink.trans (add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
  rw [Real.sq_sqrt hQ0, ← h2c] at hsq
  linarith

omit [CompleteSpace E] in
lemma integral_le_of_ae_le_const [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    {C : ℝ} (h : ∀ᵐ ω ∂μ, f ω ≤ C) : ∫ ω, f ω ∂μ ≤ C := by
  have := integral_mono_ae hf (integrable_const C) h
  simpa using this

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma memLp_of_bounded_updates [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (t : ℕ) : MemLp (u t) 2 μ :=
  MemLp.of_bound ((hadapt t).mono (ℱ.le _)).aestronglyMeasurable G (hG t)

/-- `ass:gradient_variance` + `ass:update_sensitivity` give the integrated update variance bound
`E‖u_t - E[u_t|𝓕_t]‖² ≤ κ_t² σ_t²` (via `eq:update_sampling_variance`). -/
lemma integral_update_variance_le [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {u g : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t, u t =ᵐ[μ] fun ω => A t (s t ω, g t ω))
    (κ : ℕ → ℝ) (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) (t : ℕ) :
    ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ κ t ^ 2 * σ t ^ 2 := by
  rw [← integral_condExp (ℱ.le t)]
  exact integral_le_of_ae_le_const integrable_condExp
    (update_sampling_variance_ae (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) (hu t) (hupd t) (hκ t)
      (hsens t) (hvar t))

lemma one_sub_weight_sq_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (T : ℕ) :
    0 ≤ 1 - ∑ t ∈ range (T + 1), weight β T t ^ 2 := by
  have hle : ∑ t ∈ range (T + 1), weight β T t ^ 2 ≤ ∑ t ∈ range (T + 1), weight β T t := by
    refine sum_le_sum fun t ht => ?_
    have hq0 := weight_nonneg hβ0 hβ1 T t
    have hq1 : weight β T t ≤ 1 := by
      have h1 := single_le_sum (f := fun s => weight β T s)
        (fun s _ => weight_nonneg hβ0 hβ1 T s) ht
      linarith [weight_sum β T]
    nlinarith
  linarith [weight_sum β T]

/-- **`thm:explicit_history`** (appendix C, general schedule `β_t ∈ (0, 1)`):
moment bounds `eq:explicit_history_upper`, lower bound `eq:explicit_history`, and second-moment
bounds for `c_T`. -/
theorem explicit_history [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W)
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t, u t =ᵐ[μ] fun ω => A t (s t ω, g t ω))
    (κ : ℕ → ℝ) (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) :
    -- (1a) `eq:explicit_history_upper`, every `T ≥ 1`
    (∀ (T : ℕ) (hT : 1 ≤ T),
      ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
        ≤ min (min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
            ((specUpper β T hT * G ^ 2 / 2)
              * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) ∧
    -- (1b) diameter and mean–noise bounds for every `T` (including `T = 0`)
    (∀ T : ℕ, ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
        ≤ min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) ∧
    -- (2) lower bound `eq:explicit_history`
    (∀ ς : ℕ → ℝ,
      (∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) →
      ∀ T : ℕ, (1 / 2 : ℝ) * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ς t ^ 2
        ≤ ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ) ∧
    -- (3) second moment bound
    (∀ T : ℕ, ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ^ 2 ∂μ
        ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2)
          * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ) ∧
    -- (4) combined second moment bound
    (∀ (T : ℕ) (hT : 1 ≤ T),
      ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ^ 2 ∂μ
        ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2)
          * min (min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
            ((specUpper β T hT * G ^ 2 / 2)
              * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) := by
  have hβ0' : ∀ t, 0 ≤ β t := fun t => (hβ0 t).le
  have hβ1' : ∀ t, β t ≤ 1 := fun t => (hβ1 t).le
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  set c : Ω → ℕ → ℝ := fun ω T => histMin β (online (w₀ ω) α fun t => u t ω) T with hc
  have hci : ∀ T, Integrable (fun ω => c ω T) μ :=
    fun T => integrable_cT (fun t => (hβ0 t).ne') w₀ α hu T
  have hdiam_ae : ∀ T, ∀ᵐ ω ∂μ,
      c ω T ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) := by
    intro T
    filter_upwards [hiter] with ω hω
    exact histMin_le_domain hβ0' hβ1' _ T fun i _ j _ => hW _ (hω i) _ (hω j)
  have hdiam : ∀ T, ∫ ω, c ω T ∂μ
      ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) :=
    fun T => integral_le_of_ae_le_const (hci T) (hdiam_ae T)
  have hv : ∀ t, ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ κ t ^ 2 * σ t ^ 2 :=
    integral_update_variance_le ℱ hu hg hgL σ hvar s hs A hA hupd κ hκ hsens
  have hmn := fun T => history_mean_noise_of_variance ℱ hβ0 hβ1 w₀ (fun t => (hα t).le)
    hadapt hu hG (fun t => κ t ^ 2 * σ t ^ 2) hv T
  have hspec : ∀ (T : ℕ) (hT : 1 ≤ T),
      ∫ ω, c ω T ∂μ ≤ (specUpper β T hT * G ^ 2 / 2)
        * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T := by
    intro T hT
    refine integral_le_of_ae_le_const (hci T) ?_
    filter_upwards [ae_all_iff.2 hG] with ω hω
    exact histMin_spectral_le hβ0 hβ1 (w₀ ω) α (fun t => u t ω) hω hT
  have hall : ∀ (T : ℕ) (hT : 1 ≤ T),
      ∫ ω, c ω T ∂μ
        ≤ min (min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
            ((specUpper β T hT * G ^ 2 / 2)
              * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2) :=
    fun T hT => le_min (le_min (hdiam T) (hspec T hT)) (hmn T)
  have hsq : ∀ T : ℕ, ∫ ω, c ω T ^ 2 ∂μ
      ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) * ∫ ω, c ω T ∂μ := by
    intro T
    set K := (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2)
    have hpt : ∀ᵐ ω ∂μ, c ω T ^ 2 ≤ K * c ω T := by
      filter_upwards [hiter] with ω hω
      exact histMin_sq_le hβ0' hβ1' _ T fun i _ j _ => hW _ (hω i) _ (hω j)
    have hi2 : Integrable (fun ω => c ω T ^ 2) μ := by
      refine ((hci T).const_mul K).mono' ((hci T).aestronglyMeasurable.pow 2) ?_
      filter_upwards [hpt] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hω
    rw [← integral_const_mul]
    exact integral_mono_ae hi2 ((hci T).const_mul K) hpt
  refine ⟨hall, fun T => le_min (hdiam T) (hmn T),
    fun ς hς T => explicit_history_lower ℱ hβ0 hβ1 w₀ α hadapt hu ς hς T,
    hsq, fun T hT => ?_⟩
  refine (hsq T).trans (mul_le_mul_of_nonneg_left (hall T hT) ?_)
  exact mul_nonneg (by positivity) (one_sub_weight_sq_nonneg hβ0' hβ1' T)

/-! ### Constant step sizes and independent minibatches -/

omit [CompleteSpace E] in
/-- Diameter bound in expectation. -/
lemma expected_histMin_le_domain [IsProbabilityMeasure μ] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ)
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W) (T : ℕ) :
    ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) := by
  refine integral_le_of_ae_le_const (integrable_cT (fun t => (hβ0 t).ne') w₀ α hu T) ?_
  filter_upwards [hiter] with ω hω
  exact histMin_le_domain (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) _ T
    fun i _ j _ => hW _ (hω i) _ (hω j)

omit [CompleteSpace E] in
/-- Spectral bound in expectation. -/
lemma expected_histMin_le_spectral [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {β : ℕ → ℝ}
    (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      ≤ (specUpper β T hT * G ^ 2 / 2)
          * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T := by
  refine integral_le_of_ae_le_const (integrable_cT (fun t => (hβ0 t).ne') w₀ α hu T) ?_
  filter_upwards [ae_all_iff.2 hG] with ω hω
  exact histMin_spectral_le hβ0 hβ1 (w₀ ω) α (fun t => u t ω) hω hT

/-- `ass:minibatch_sampling` + `ass:sample_gradient_variance` give `ass:gradient_variance` with
`σ_t² = σ² / b₀` for `g_t = b₀⁻¹ ∑_i g_{t,i}` (via `lem:minibatch_moments`). -/
lemma minibatch_gradient_variance [IsFiniteMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {b₀ : ℕ} (hb₀ : 1 ≤ b₀) {gs : Fin b₀ → Ω → E}
    (hgs : ∀ i, Measurable[m₀] (gs i)) (hgsL : ∀ i, MemLp (gs i) 2 μ)
    (hind : ∀ i j, i ≠ j → ∀ᵐ ω ∂μ, condLaw m (fun ω => (gs i ω, gs j ω)) μ ω
      = (condLaw m (gs i) μ ω).prod (condLaw m (gs j) μ ω))
    {grad : Ω → E} (hgrad : StronglyMeasurable[m] grad) (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad)
    (σ : ℝ) (hsv : ∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2) :
    Measurable[m₀] (minibatch gs) ∧ MemLp (minibatch gs) 2 μ ∧
      μ[fun ω => ‖minibatch gs ω - μ[minibatch gs | m] ω‖ ^ 2 | m] ≤ᵐ[μ]
        fun _ => (σ / √(b₀ : ℝ)) ^ 2 := by
  obtain ⟨h1, h2⟩ := minibatch_moments_condLaw hm hb₀ hgs hgsL hind hgrad hmean
  have h2' := h2 σ hsv
  have hmeas : Measurable[m₀] (minibatch gs) := by
    unfold minibatch
    exact (Finset.measurable_sum _ fun i _ => hgs i).const_smul _
  have hL : MemLp (minibatch gs) 2 μ := by
    unfold minibatch
    exact (memLp_finsetSum _ fun i _ => hgsL i).const_smul _
  have hgi : Integrable (minibatch gs) μ := hL.integrable one_le_two
  have hgradi : Integrable grad μ := integrable_condExp.congr (hmean ⟨0, hb₀⟩)
  have hcg : μ[grad | m] = grad := condExp_of_stronglyMeasurable hm hgrad hgradi
  have hce : μ[minibatch gs | m] =ᵐ[μ] grad := by
    have hsub := condExp_sub (m := m) hgi hgradi
    filter_upwards [hsub, h1] with ω e1 e2
    have e2' : μ[minibatch gs - grad | m] ω = 0 := e2
    rw [e2', Pi.sub_apply, hcg] at e1
    exact sub_eq_zero.1 e1.symm
  have hcong : (fun ω => ‖minibatch gs ω - μ[minibatch gs | m] ω‖ ^ 2) =ᵐ[μ]
      fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 := by
    filter_upwards [hce] with ω hω
    rw [hω]
  refine ⟨hmeas, hL, ?_⟩
  filter_upwards [condExp_congr_ae (m := m) hcong, h2'] with ω e1 e2
  rw [e1, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact e2

/-- **`thm:explicit_history`, constant-step minibatch specialization**
(`eq:history_minibatch_explicit`, general schedule `β_t ∈ (0, 1)`). -/
theorem history_constant [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {α : ℝ}
    (hα : 0 < α) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (gs : ℕ → Fin b₀ → Ω → E) (hgs : ∀ t i, Measurable (gs t i))
    (hgsL : ∀ t i, MemLp (gs t i) 2 μ)
    (hind : ∀ t i j, i ≠ j → ∀ᵐ ω ∂μ, condLaw (ℱ t) (fun ω => (gs t i ω, gs t j ω)) μ ω
      = (condLaw (ℱ t) (gs t i) μ ω).prod (condLaw (ℱ t) (gs t j) μ ω))
    (grad : ℕ → Ω → E) (hgrad : ∀ t, StronglyMeasurable[ℱ t] (grad t))
    (hmean : ∀ t i, μ[gs t i | ℱ t] =ᵐ[μ] grad t) (hg_eq : ∀ t, g t = minibatch (gs t))
    (σ : ℝ) (hsv : ∀ t i, μ[fun ω => ‖gs t i ω - grad t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t, u t =ᵐ[μ] fun ω => A t (s t ω, g t ω))
    (κt : ℕ → ℝ) (hκt : ∀ t, 0 ≤ κt t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κt t * ‖x - y‖)
    {κ : ℝ} (hκ : ∀ t, κt t ≤ κ)
    {U : ℝ} (hU : ∀ t, √(∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) ≤ U) (T : ℕ) :
    -- (1) `eq:history_minibatch_explicit`
    ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
      ≤ α ^ 2 / 2 * (U * √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j)
        + √((∑ t ∈ range T, histKernel β T t t) * min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀))) ^ 2 ∧
    -- (2) constant lower bound
    (∀ ς : ℝ, (∀ t < T, ς ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) →
      (α ^ 2 * ς ^ 2 / 2) * ∑ t ∈ range T, (1 - β t) * retProd β t T
        ≤ ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ) ∧
    -- (3) minimum with the diameter and spectral bounds
    (∀ (W : Set E) (D : ℝ), (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D) →
      (∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) (fun _ => α) (fun s => u s ω) t ∈ W) →
      ∀ (hT : 1 ≤ T),
      ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
        ≤ min (min (α ^ 2 / 2 * (U * √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j)
              + √((∑ t ∈ range T, histKernel β T t t) * min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀))) ^ 2)
            ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2)))
          ((specUpper β T hT * G ^ 2 / 2)
            * ∑ t ∈ range T, α ^ 2 * (1 - β t) * retProd β t T)) := by
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  have hmb := fun t => minibatch_gradient_variance (ℱ.le t) hb₀ (hgs t) (hgsL t) (hind t)
    (hgrad t) (hmean t) σ (hsv t)
  have hgm : ∀ t, Measurable (g t) := fun t => (hg_eq t) ▸ (hmb t).1
  have hgL : ∀ t, MemLp (g t) 2 μ := fun t => (hg_eq t) ▸ (hmb t).2.1
  have hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ => (σ / √(b₀ : ℝ)) ^ 2 := fun t => (hg_eq t) ▸ (hmb t).2.2
  have hv := integral_update_variance_le ℱ hu hgm hgL (fun _ => σ / √(b₀ : ℝ)) hvar s hs A hA
    hupd κt hκt hsens
  have hmn := history_mean_noise_of_variance ℱ hβ0 hβ1 w₀ (α := fun _ => α) (fun _ => hα.le)
    hadapt hu hG (fun t => κt t ^ 2 * (σ / √(b₀ : ℝ)) ^ 2) hv T
  set Ksum := ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j with hKsum_def
  set Ktr := ∑ t ∈ range T, histKernel β T t t with hKtr_def
  set mm := min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀) with hmm
  have hK : ∀ i j, 0 ≤ histKernel β T i j :=
    histKernel_nonneg (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) T
  have hKsum0 : 0 ≤ Ksum := sum_nonneg fun i _ => sum_nonneg fun j _ => hK i j
  have hKtr0 : 0 ≤ Ktr := sum_nonneg fun t _ => hK t t
  have hmm0 : 0 ≤ mm := le_min (sq_nonneg _) (by positivity)
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU 0)
  set M := ∑ i ∈ range T, ∑ j ∈ range T, α * α * histKernel β T i j
    * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ) with hM
  have hMle : M ≤ (α * U * √Ksum) ^ 2 := by
    have h1 : M ≤ α ^ 2 * U ^ 2 * Ksum := by
      rw [hKsum_def, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hi := hU i
      have hj := hU j
      have h0 : 0 ≤ α * α * histKernel β T i j := mul_nonneg (mul_self_nonneg α) (hK i j)
      have := mul_le_mul hi hj (Real.sqrt_nonneg _) hU0
      have := mul_le_mul_of_nonneg_left this h0
      nlinarith
    have e : (α * U * √Ksum) ^ 2 = α ^ 2 * U ^ 2 * Ksum := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hKsum0]
    rw [e]; exact h1
  set N := ∑ t ∈ range T, α ^ 2 * histKernel β T t t
    * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κt t ^ 2 * (σ / √(b₀ : ℝ)) ^ 2) with hN
  have hNle : N ≤ (α * √(Ktr * mm)) ^ 2 := by
    have h1 : N ≤ α ^ 2 * mm * Ktr := by
      rw [hKtr_def, mul_sum]
      refine sum_le_sum fun t _ => ?_
      have hx : 0 ≤ ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hb : (0 : ℝ) < b₀ := by exact_mod_cast (by omega : 0 < b₀)
      have hκ2 : κt t ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (hκt t) (hκ t) 2
      have hmin : min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κt t ^ 2 * (σ / √(b₀ : ℝ)) ^ 2)
          ≤ mm := by
        refine min_le_min (by linarith) ?_
        rw [div_pow, Real.sq_sqrt hb.le, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _)) hb.le
      have h0 : 0 ≤ α ^ 2 * histKernel β T t t := mul_nonneg (sq_nonneg _) (hK t t)
      have := mul_le_mul_of_nonneg_left hmin h0
      nlinarith
    have e : (α * √(Ktr * mm)) ^ 2 = α ^ 2 * mm * Ktr := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hKtr0 hmm0)]; ring
    rw [e]; exact h1
  have hexplicit : ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
      ≤ α ^ 2 / 2 * (U * √Ksum + √(Ktr * mm)) ^ 2 := by
    refine hmn.trans ?_
    have hsM : √M ≤ α * U * √Ksum := by
      rw [Real.sqrt_le_left (by positivity)]; exact hMle
    have hsN : √N ≤ α * √(Ktr * mm) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hNle
    have hsum := add_le_add hsM hsN
    have hsq := pow_le_pow_left₀ (by positivity) hsum 2
    have e : (α * U * √Ksum + α * √(Ktr * mm)) ^ 2 = α ^ 2 * (U * √Ksum + √(Ktr * mm)) ^ 2 := by
      rw [show α * U * √Ksum + α * √(Ktr * mm) = α * (U * √Ksum + √(Ktr * mm)) by ring, mul_pow]
    rw [e] at hsq
    simp only [hM, hN] at hsq
    linarith
  refine ⟨hexplicit, fun ς hς => ?_, fun W D hW hiter hT => ?_⟩
  · set ς' : ℕ → ℝ := fun t => if t < T then ς else 0 with hς'
    have hς'b : ∀ t, ς' t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ := by
      intro t
      by_cases ht : t < T
      · simp only [hς', ht, ↓reduceIte]; exact hς t ht
      · simp only [hς', ht, ↓reduceIte]
        rw [integral_condExp (ℱ.le t)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact integral_nonneg fun _ => sq_nonneg _
    have hl := explicit_history_lower ℱ hβ0 hβ1 w₀ (fun _ => α) hadapt hu ς' hς'b T
    have hsum : (1 / 2 : ℝ) * ∑ t ∈ range T, α ^ 2 * (1 - β t) * retProd β t T * ς' t ^ 2
        = (α ^ 2 * ς ^ 2 / 2) * ∑ t ∈ range T, (1 - β t) * retProd β t T := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      simp only [hς', mem_range.1 ht, ↓reduceIte]
      ring
    rwa [hsum] at hl
  · refine le_min (le_min hexplicit
      (expected_histMin_le_domain hβ0 hβ1 w₀ (fun _ => α) hu W hW hiter T)) ?_
    exact expected_histMin_le_spectral hβ0 hβ1 w₀ (fun _ => α) hu hG hT

end

end EMA
