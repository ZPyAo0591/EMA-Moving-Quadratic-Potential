/-
Stochastic historical geometry (appendix C, `thm:explicit_history`, proof displays
`eq:geometry_conditional`, `eq:geometry_noise_lower`, `eq:geometry_fluctuation_bound`,
`eq:history_mean_noise`).

Setting: probability space `(Ω, m₀, μ)` with filtration `ℱ : Filtration ℕ m₀`; `E` a real
inner product space (paper `ℝ^d`); deterministic `β` and `α_t`; random updates
`u_t : Ω → E`, `𝓕_{t+1}`-strongly measurable; any (random) initial point `w₀ : Ω → E`. The random
history is `w_t(ω) = online (w₀ ω) α (u · ω) t` and `c_T(ω) = histMin β (w(ω)) T`.

The deterministic part of each argument is in `EMA.Geometry.HistoryInputs`; here we take
expectations.

* `two_histMin_kernel` : pathwise `2 c_T = ∑_{i,j<T} (K_T)_{ij} ⟪α_i u_i, α_j u_j⟫` (dimension-free
  trace form of `eq:geometry_kernel`).
* `expected_histMin_conditional` : trace of `eq:geometry_conditional`,
  `2 E c_T = (1-β) ∑_{t<T} β^{T-t} (E‖w̃_t - w_t + α_t E[u_t|𝓕_t]‖² + α_t² E‖u_t - E[u_t|𝓕_t]‖²)`.
* `kernel_minkowski_L2` : Minkowski for `(E ∑ K_{ij}⟪a_i,a_j⟫)^{1/2}` (first step of
  `eq:history_mean_noise`).
* `history_mean_noise_of_variance` : `eq:history_mean_noise` from an integrated variance bound.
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

/-- `w̃_t - w_t = ∑_{s<t} β^{t-s} (α_s u_s)`. -/
lemma lag_online_eq_smul (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    lag β (online w₀ α u) t = ∑ i ∈ range t, β ^ (t - i) • (α i • u i) := by
  rw [lag_online_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm]

/-- Pathwise trace form of `eq:geometry_kernel` (any real inner product space, `β ≠ 0`):
`2 c_T = ∑_{i,j<T} (K_T)_{ij} ⟪α_i u_i, α_j u_j⟫`. -/
theorem two_histMin_kernel {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * ⟪α i • u i, α j • u j⟫ := by
  rw [kernel_quadratic_vec hβ, compression_potential hβ, sum_Icc_one_eq_sum_range]
  simp_rw [lag_online_eq_smul]
  rw [← mul_assoc]
  congr 1
  field_simp

end Pathwise

/-! ### Expectations -/

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The kernel form `Q(a)(ω) = ∑_{i,j<T} (K_T)_{ij} ⟪a_i ω, a_j ω⟫`. -/
def kernelForm (β : ℝ) (T : ℕ) (a : ℕ → Ω → E) (ω : Ω) : ℝ :=
  ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * ⟪a i ω, a j ω⟫

omit [CompleteSpace E] in
lemma integrable_kernelForm (β : ℝ) (T : ℕ) {a : ℕ → Ω → E} (ha : ∀ i, MemLp (a i) 2 μ) :
    Integrable (kernelForm β T a) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_inner_of_memLp (ha i) (ha j)).const_mul _

omit [CompleteSpace E] in
lemma integral_kernelForm (β : ℝ) (T : ℕ) {a : ℕ → Ω → E} (ha : ∀ i, MemLp (a i) 2 μ) :
    ∫ ω, kernelForm β T a ω ∂μ
      = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * ∫ ω, ⟪a i ω, a j ω⟫ ∂μ := by
  unfold kernelForm
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_inner_of_memLp (ha i) (ha j)).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_inner_of_memLp (ha i) (ha j)).const_mul _]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

omit [CompleteSpace E] in
lemma kernelForm_nonneg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℕ) (a : ℕ → Ω → E) (ω : Ω) :
    0 ≤ kernelForm β T a ω :=
  kernel_form_nonneg hβ0 hβ1 (fun i => a i ω) T

omit [CompleteSpace E] in
/-- Minkowski inequality for the `L²(Ω)`-kernel seminorm `(E ∑ (K_T)_{ij} ⟪a_i, a_j⟫)^{1/2}`
(`0 < β ≤ 1`): the first inequality of `eq:history_mean_noise`. -/
theorem kernel_minkowski_L2 [IsFiniteMeasure μ] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℕ)
    {a b : ℕ → Ω → E} (ha : ∀ i, MemLp (a i) 2 μ) (hb : ∀ i, MemLp (b i) 2 μ) :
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
  -- pointwise: `Q(a+b) ≤ Q(a) + Q(b) + 2 X Y`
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
    exact (le_of_le_of_eq hsq e)
  have hint : ∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ
      ≤ ∫ ω, (kernelForm β T a ω + kernelForm β T b ω + 2 * (X ω * Y ω)) ∂μ :=
    integral_mono iAB ((iA.add iB).add (iXY.const_mul 2)) hpt
  have iAB' : Integrable (fun ω => kernelForm β T a ω + kernelForm β T b ω) μ := iA.add iB
  rw [integral_add iAB' (iXY.const_mul 2), integral_add iA iB, integral_const_mul] at hint
  -- Cauchy–Schwarz for `E[XY]`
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

/-- Conditional Pythagoras for one step: for `𝒢`-measurable square-integrable `Z`,
`E‖Z + c x‖² = E‖Z + c E[x|𝒢]‖² + c² E‖x - E[x|𝒢]‖²`. -/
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

/-- `w̃_t - w_t = ∑_{s<t} α_s β^{t-s} u_s` as a random variable. -/
def lagR (β : ℝ) (α : ℕ → ℝ) (u : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  ∑ s ∈ range t, (α s * β ^ (t - s)) • u s ω

omit [CompleteSpace E] in
lemma lag_eq_lagR (β : ℝ) (w₀ : Ω → E) (α : ℕ → ℝ) (u : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    lag β (online (w₀ ω) α fun s => u s ω) t = lagR β α u t ω :=
  lag_online_eq β (w₀ ω) α (fun s => u s ω) t

omit [CompleteSpace E] in
lemma stronglyMeasurable_lagR (ℱ : Filtration ℕ m₀) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (β : ℝ) (α : ℕ → ℝ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (lagR β α u t) := by
  unfold lagR
  refine Finset.stronglyMeasurable_fun_sum _ fun s hs => ?_
  exact ((hadapt s).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hs)))).const_smul _

omit [CompleteSpace E] in
lemma memLp_lagR {u : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ) (β : ℝ) (α : ℕ → ℝ) (t : ℕ) :
    MemLp (lagR β α u t) 2 μ := by
  unfold lagR
  exact memLp_finsetSum _ fun s _ => (hu s).const_smul _

omit [CompleteSpace E] in
/-- Pathwise: `2 c_T = (1-β) ∑_{t<T} β^{T-t} ‖w̃_t - w_t + α_t u_t‖²` (`β ≠ 0`). -/
lemma two_histMin_lag_step {β : ℝ} (hβ : β ≠ 0) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      = (1 - β) * ∑ t ∈ range T, β ^ (T - t) * ‖lag β (online w₀ α u) t + α t • u t‖ ^ 2 := by
  rw [compression_potential hβ, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hT : T - t = (T - (t + 1)) + 1 := by have := mem_range.1 ht; omega
  rw [lag_online_succ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hT, pow_succ]
  field_simp
  ring

omit [CompleteSpace E] in
/-- Pathwise kernel identity for the random history. -/
lemma two_cT_eq_kernelForm {β : ℝ} (hβ : β ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ) (u : ℕ → Ω → E)
    (T : ℕ) (ω : Ω) :
    2 * histMin β (online (w₀ ω) α fun t => u t ω) T
      = kernelForm β T (fun i ω => α i • u i ω) ω :=
  two_histMin_kernel hβ (w₀ ω) α (fun t => u t ω) T

omit [CompleteSpace E] in
lemma integrable_cT [IsFiniteMeasure μ] {β : ℝ} (hβ : β ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ)
    {u : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    Integrable (fun ω => histMin β (online (w₀ ω) α fun t => u t ω) T) μ := by
  have h := (integrable_kernelForm β T (a := fun i ω => α i • u i ω)
    (fun i => (hu i).const_smul (α i)) (μ := μ)).const_mul (1 / 2 : ℝ)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  have := two_cT_eq_kernelForm hβ w₀ α u T ω
  show 1 / 2 * kernelForm β T (fun i ω => α i • u i ω) ω = _
  linarith

/-- Trace of `eq:geometry_conditional`:
`2 E c_T = (1-β) ∑_{t<T} β^{T-t} (E‖w̃_t - w_t + α_t E[u_t|𝓕_t]‖² + α_t² E‖u_t - E[u_t|𝓕_t]‖²)`. -/
theorem expected_histMin_conditional [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℝ}
    (hβ : β ≠ 0) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    2 * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      = (1 - β) * ∑ t ∈ range T, β ^ (T - t) *
          (∫ ω, ‖lag β (online (w₀ ω) α fun s => u s ω) t + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ
            + α t ^ 2 * ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ) := by
  have hL : ∀ t, MemLp (lagR β α u t) 2 μ := memLp_lagR hu β α
  have hstep : ∀ t, ∫ ω, ‖lagR β α u t ω + α t • u t ω‖ ^ 2 ∂μ
      = ∫ ω, ‖lagR β α u t ω + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ
        + α t ^ 2 * ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ := fun t =>
    integral_norm_add_centered (ℱ.le t) (hL t)
      (stronglyMeasurable_lagR ℱ hadapt β α t).aestronglyMeasurable (hu t) (α t)
  have hint : ∀ t, Integrable (fun ω => β ^ (T - t) * ‖lagR β α u t ω + α t • u t ω‖ ^ 2) μ :=
    fun t => (integrable_norm_sq_of_memLp ((hL t).add ((hu t).const_smul (α t)))).const_mul _
  have hpt : (fun ω => 2 * histMin β (online (w₀ ω) α fun t => u t ω) T) = fun ω =>
      (1 - β) * ∑ t ∈ range T, β ^ (T - t) * ‖lagR β α u t ω + α t • u t ω‖ ^ 2 := by
    funext ω
    rw [two_histMin_lag_step hβ]
    simp only [lag_eq_lagR]
  rw [← integral_const_mul, hpt, integral_const_mul, integral_finsetSum _ fun t _ => hint t]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, hstep t]
  simp only [lag_eq_lagR]

/-- `eq:geometry_noise_lower` in trace form and the lower bound in `eq:explicit_history`:
if `E tr Cov(u_t | 𝓕_t) ≥ ς_t²`, then `(1-β)/2 ∑_{t<T} α_t² β^{T-t} ς_t² ≤ E c_T`. -/
theorem explicit_history_lower [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ)
    (ς : ℕ → ℝ)
    (hς : ∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) (T : ℕ) :
    (1 - β) / 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2
      ≤ ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ := by
  have h := expected_histMin_conditional ℱ hβ0.ne' w₀ α hadapt hu T
  have hvar : ∀ t, ς t ^ 2 ≤ ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ := fun t => by
    rw [← integral_condExp (ℱ.le t)]; exact hς t
  have hsum : ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2
      ≤ ∑ t ∈ range T, β ^ (T - t) *
          (∫ ω, ‖lag β (online (w₀ ω) α fun s => u s ω) t + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ
            + α t ^ 2 * ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ) := by
    refine sum_le_sum fun t _ => ?_
    have h1 : 0 ≤ ∫ ω, ‖lag β (online (w₀ ω) α fun s => u s ω) t + α t • μ[u t | ℱ t] ω‖ ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ β ^ (T - t) := pow_nonneg hβ0.le _
    have := mul_le_mul_of_nonneg_left (hvar t) (mul_nonneg hb (sq_nonneg (α t)))
    nlinarith
  have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 1 - β)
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
`E‖u_t - E[u_t|𝓕_t]‖² ≤ v_t` (deterministic `v_t`; nonnegative steps `α_t ≥ 0`):
`E c_T ≤ ½ ( (∑_{i,j<T} α_iα_j (K_T)_{ij} ‖E[u_i|𝓕_i]‖_{L²} ‖E[u_j|𝓕_j]‖_{L²})^{1/2}
  + (∑_{t<T} α_t² (K_T)_{tt} min{G² - ‖E[u_t|𝓕_t]‖²_{L²}, v_t})^{1/2} )²`. -/
theorem history_mean_noise_of_variance [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : Ω → E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t)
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
  have hK : ∀ i j, 0 ≤ histKernel β T i j := histKernel_nonneg hβ0.le hβ1.le T
  -- `2 E c_T = E Q(a + b)`
  have h2c : 2 * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      = ∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ := by
    rw [← integral_const_mul, hab]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      two_cT_eq_kernelForm hβ0.ne' w₀ α u T ω)
  have hmink := kernel_minkowski_L2 hβ0 hβ1.le T ha hb (μ := μ)
  -- mean term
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
  -- noise term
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
      have h0 : 0 ≤ histKernel β T i i * (α i * α i) := mul_nonneg (hK i i)
        (mul_self_nonneg _)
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
  -- combine
  have hQ0 : 0 ≤ ∫ ω, kernelForm β T (fun i ω => a i ω + b i ω) ω ∂μ :=
    integral_nonneg fun ω => kernelForm_nonneg hβ0 hβ1.le T _ ω
  have hA0 : 0 ≤ ∫ ω, kernelForm β T a ω ∂μ :=
    integral_nonneg fun ω => kernelForm_nonneg hβ0 hβ1.le T _ ω
  have hB0 : 0 ≤ ∫ ω, kernelForm β T b ω ∂μ :=
    integral_nonneg fun ω => kernelForm_nonneg hβ0 hβ1.le T _ ω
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

/-- ass:gradient_variance + ass:update_sensitivity give the integrated update variance bound
`E‖u_t - E[u_t|𝓕_t]‖² ≤ κ_t² σ_t²` (via `eq:update_sampling_variance`). -/
lemma integral_update_variance_le [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {u g : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) (t : ℕ) :
    ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ κ t ^ 2 * σ t ^ 2 := by
  have hu_eq : u t = fun ω => A t (s t ω, g t ω) := funext (hupd t)
  have huL : MemLp (fun ω => A t (s t ω, g t ω)) 2 μ := hu_eq ▸ hu t
  rw [← integral_condExp (ℱ.le t)]
  refine integral_le_of_ae_le_const integrable_condExp ?_
  rw [hu_eq]
  exact update_sampling_variance (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) huL (hκ t)
    (hsens t) (hvar t)

/-- `thm:explicit_history`, moment bounds (first part of the theorem).

Setting: probability space with filtration `ℱ`; `E` a finite-dimensional real inner product space
(paper `ℝ^d`); `0 < β < 1`; deterministic `α_t > 0`; `u_t` `𝓕_{t+1}`-strongly measurable; any
initial point `w₀ : Ω → E`; history `w_t(ω) = online (w₀ ω) α (u · ω) t`;
`c_T(ω) = histMin β (w(ω)) T`. Hypotheses:
* ass:bounded_domain: a set `W` of diameter `≤ D` contains all iterates a.s.;
* ass:bounded_updates: `‖u_t‖ ≤ G` a.s.;
* ass:gradient_variance: `g_t` measurable, square integrable,
  `E[‖g_t - E[g_t|𝓕_t]‖² | 𝓕_t] ≤ σ_t²`;
* ass:update_sensitivity: `u_t = A_t(s_t, g_t)` with `𝓕_t`-measurable state `s_t`, jointly
  measurable `A_t`, and `A_t(s_t, ·)` `κ_t`-Lipschitz on the conditional support of `g_t`.
Conclusions (`m_t = E[u_t|𝓕_t]`, `‖m_t‖_{L²} = (E‖m_t‖²)^{1/2}`):
1. `eq:explicit_history_constants` for every `T ≥ 1` and the root `θ_T`; for every `T`
   (including `T = 0`) also the version without the spectral term;
2. the lower bound in `eq:explicit_history` for every `ς` with `E tr Cov(u_t|𝓕_t) ≥ ς_t²`;
3. `E c_T² ≤ βD²(1-β^{2T})/(2(1+β)) E c_T`, and its combination with item 1. -/
theorem explicit_history [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W)
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) :
    -- (1a) `eq:explicit_history_constants`, every `T ≥ 1`, `θ = θ_T`
    (∀ T : ℕ, 1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
        ≤ 1 / 2 * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) ∧
    -- (1b) the diameter and mean–noise terms for every `T` (no root needed)
    (∀ T : ℕ, ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
        ≤ 1 / 2 * min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) ∧
    -- (2) lower bound of `eq:explicit_history`
    (∀ ς : ℕ → ℝ,
      (∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) →
      ∀ T : ℕ, (1 - β) / 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2
        ≤ ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ) ∧
    -- (3) second moment of `eq:explicit_history`
    (∀ T : ℕ, ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ^ 2 ∂μ
        ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))
          * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ) ∧
    -- (4) "substituting `eq:explicit_history_constants` into the second inequality"
    (∀ T : ℕ, 1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ^ 2 ∂μ
        ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))
          * (1 / 2 * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2))) := by
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  set c : Ω → ℕ → ℝ := fun ω T => histMin β (online (w₀ ω) α fun t => u t ω) T with hc
  have hci : ∀ T, Integrable (fun ω => c ω T) μ := fun T => integrable_cT hβ0.ne' w₀ α hu T
  have hc0 : ∀ ω T, 0 ≤ c ω T := fun ω T => histMin_nonneg hβ0.le hβ1.le _ T
  -- pathwise diameter bound
  have hdiam_ae : ∀ T, ∀ᵐ ω ∂μ, c ω T ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)) := by
    intro T
    filter_upwards [hiter] with ω hω
    exact histMin_le_domain hβ0.le hβ1.le _ T fun i _ j _ => hW _ (hω i) _ (hω j)
  have hdiam : ∀ T, ∫ ω, c ω T ∂μ ≤ 1 / 2 * (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β)) := by
    intro T
    have := integral_le_of_ae_le_const (hci T) (hdiam_ae T)
    have e : β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))
        = 1 / 2 * (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β)) := by
      field_simp
    linarith
  -- mean–noise bound
  have hv : ∀ t, ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ κ t ^ 2 * σ t ^ 2 :=
    integral_update_variance_le ℱ hu hg hgL σ hvar s hs A hA hupd κ hκ hsens
  have hmn := fun T => history_mean_noise_of_variance ℱ hβ0 hβ1 w₀ (fun t => (hα t).le)
    hadapt hu hG (fun t => κ t ^ 2 * σ t ^ 2) hv T
  -- spectral bound
  have hspec : ∀ T : ℕ, 1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, c ω T ∂μ ≤ 1 / 2 * ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ)
        * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)) := by
    intro T hT θ hθ hroot
    refine integral_le_of_ae_le_const (hci T) ?_
    filter_upwards [ae_all_iff.2 hG] with ω hω
    exact histMin_spectral_le hβ0 hβ1 (w₀ ω) α (fun t => u t ω) hω hT hθ hroot
  have hhalf : ∀ x y : ℝ, 1 / 2 * min x y = min (1 / 2 * x) (1 / 2 * y) := fun x y =>
    mul_min_of_nonneg _ _ (by norm_num)
  have hall : ∀ T : ℕ, 1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, c ω T ∂μ
        ≤ 1 / 2 * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2) := by
    intro T hT θ hθ hroot
    rw [hhalf, hhalf]
    exact le_min (le_min (hdiam T) (hspec T hT θ hθ hroot)) (hmn T)
  -- second moment
  have hsq : ∀ T : ℕ, ∫ ω, c ω T ^ 2 ∂μ
      ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)) * ∫ ω, c ω T ∂μ := by
    intro T
    set K := β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))
    have hpt : ∀ᵐ ω ∂μ, c ω T ^ 2 ≤ K * c ω T := by
      filter_upwards [hiter] with ω hω
      exact histMin_sq_le hβ0.le hβ1.le _ T fun i _ j _ => hW _ (hω i) _ (hω j)
    have hi2 : Integrable (fun ω => c ω T ^ 2) μ := by
      refine ((hci T).const_mul K).mono' ((hci T).aestronglyMeasurable.pow 2) ?_
      filter_upwards [hpt] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hω
    rw [← integral_const_mul]
    exact integral_mono_ae hi2 ((hci T).const_mul K) hpt
  refine ⟨hall, fun T => ?_, fun ς hς T => explicit_history_lower ℱ hβ0 hβ1 w₀ α hadapt hu ς hς T,
    hsq, fun T hT θ hθ hroot => ?_⟩
  · rw [hhalf]
    exact le_min (hdiam T) (hmn T)
  · refine (hsq T).trans (mul_le_mul_of_nonneg_left (hall T hT θ hθ hroot) ?_)
    have hb : 0 ≤ 1 - β ^ (2 * T) := sub_nonneg.2 (pow_le_one₀ hβ0.le hβ1.le)
    positivity

/-! ### Constant step sizes and independent minibatches -/

omit [CompleteSpace E] in
/-- Diameter bound in expectation. -/
lemma expected_histMin_le_domain [IsProbabilityMeasure μ] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E} (hu : ∀ t, MemLp (u t) 2 μ)
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W) (T : ℕ) :
    ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)) := by
  refine integral_le_of_ae_le_const (integrable_cT hβ0.ne' w₀ α hu T) ?_
  filter_upwards [hiter] with ω hω
  exact histMin_le_domain hβ0.le hβ1.le _ T fun i _ j _ => hW _ (hω i) _ (hω j)

omit [CompleteSpace E] in
/-- Spectral bound in expectation (`θ = θ_T`). -/
lemma expected_histMin_le_spectral [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : Ω → E) (α : ℕ → ℝ) {u : ℕ → Ω → E}
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) {T : ℕ} (hT : 1 ≤ T)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0) :
    ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
      ≤ 1 / 2 * ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ)
        * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)) := by
  refine integral_le_of_ae_le_const (integrable_cT hβ0.ne' w₀ α hu T) ?_
  filter_upwards [ae_all_iff.2 hG] with ω hω
  exact histMin_spectral_le hβ0 hβ1 (w₀ ω) α (fun t => u t ω) hω hT hθ hroot

/-- ass:minibatch_sampling + ass:sample_gradient_variance give ass:gradient_variance with
`σ_t² = σ²/b₀` for `g_t = b₀⁻¹ ∑_i g_{t,i}` (via `lem:minibatch_moments`). -/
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
    exact (sub_eq_zero.1 e1.symm)
  have hcong : (fun ω => ‖minibatch gs ω - μ[minibatch gs | m] ω‖ ^ 2) =ᵐ[μ]
      fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 := by
    filter_upwards [hce] with ω hω
    rw [hω]
  refine ⟨hmeas, hL, ?_⟩
  filter_upwards [condExp_congr_ae (m := m) hcong, h2'] with ω e1 e2
  rw [e1, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact e2

/-- `thm:explicit_history`, constant-step part (second paragraph of the theorem), independent
of the diameter condition. Hypotheses: ass:bounded_updates; ass:minibatch_sampling with
`b_t = b₀` (sample gradients `g_{t,i}` measurable, square integrable, pairwise conditionally
independent given `𝓕_t` in the sense of regular conditional laws, `E[g_{t,i}|𝓕_t] = ∇𝓛(w_t)` for
an `𝓕_t`-measurable `∇𝓛(w_t)`, and `g_t = b₀⁻¹∑_i g_{t,i}`); ass:sample_gradient_variance
(`E[‖g_{t,i} - ∇𝓛(w_t)‖² | 𝓕_t] ≤ σ²`); ass:update_sensitivity with `κ_t ≤ κ`; `α_t = α`;
`(E‖E[u_t|𝓕_t]‖²)^{1/2} ≤ U`. (ass:gradient_variance with `σ_t² = σ²/b₀` is derived.)
Conclusions:
1. `eq:history_constant_explicit`;
2. if `E tr Cov(u_t|𝓕_t) ≥ ς²` for all `t < T`, then `E c_T ≥ α²β(1-β^T)ς²/2`;
3. under ass:bounded_domain, `E c_T` is also bounded by the diameter term and the spectral term
   of `eq:explicit_history_constants`, so by the minimum of the three. -/
theorem history_constant [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℝ} (hα : 0 < α)
    (w₀ : Ω → E) {u g : ℕ → Ω → E}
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
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κt : ℕ → ℝ)
    (hκt : ∀ t, 0 ≤ κt t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κt t * ‖x - y‖)
    {κ : ℝ} (hκ : ∀ t, κt t ≤ κ)
    {U : ℝ} (hU : ∀ t, √(∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) ≤ U) (T : ℕ) :
    -- (1) `eq:history_constant_explicit`
    ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
      ≤ α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
          / (1 - β)
        + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀)))
          ^ 2 ∧
    -- (2) constant lower bound
    (∀ ς : ℝ, (∀ t < T, ς ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) →
      α ^ 2 * β * (1 - β ^ T) * ς ^ 2 / 2
        ≤ ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ) ∧
    -- (3) minimum with the diameter and spectral bounds
    (∀ (W : Set E) (D : ℝ), (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D) →
      (∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) (fun _ => α) (fun s => u s ω) t ∈ W) →
      1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
        ≤ min (min (α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1))
                - 2 * T * (1 - β) * β ^ T) / (1 - β)
              + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2)
                * min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀))) ^ 2)
            (β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))))
          (1 / 2 * ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ)
            * ∑ t ∈ range T, α ^ 2 * β ^ (T - t)))) := by
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  -- gradient variance from the minibatch structure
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
  -- constants
  have hβ2 : β ^ 2 ≠ 1 := by nlinarith
  have h1β : 0 < 1 - β := by linarith
  set F1 := (1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T with hF1
  set F2 := (1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) with hF2
  set mm := min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀) with hmm
  have hK : ∀ i j, 0 ≤ histKernel β T i j := histKernel_nonneg hβ0.le hβ1.le T
  have hKsum := kernel_sum_eq hβ0.ne' hβ1.ne T
  have hKtr := kernel_trace_eq hβ2 T
  have hKsum0 : 0 ≤ ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hK i j
  have hKtr0 : 0 ≤ ∑ t ∈ range T, histKernel β T t t := sum_nonneg fun t _ => hK t t
  have hF1_0 : 0 ≤ F1 := by
    have e : F1 = (1 - β) ^ 2 / β * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j := by
      rw [hKsum]; field_simp; rw [hF1]; ring
    rw [e]; positivity
  have hF2_eq : ∑ t ∈ range T, histKernel β T t t = β * F2 := by
    rw [hKtr, hF2]; ring
  have hF2_0 : 0 ≤ F2 := by
    have : 0 ≤ β * F2 := hF2_eq ▸ hKtr0
    exact (mul_nonneg_iff_of_pos_left hβ0).1 this
  have hmm0 : 0 ≤ mm := le_min (sq_nonneg _) (by positivity)
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU 0)
  -- mean term
  set M := ∑ i ∈ range T, ∑ j ∈ range T, α * α * histKernel β T i j
    * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ) with hM
  have hMle : M ≤ (α * √β * U * √F1 / (1 - β)) ^ 2 := by
    have h1 : M ≤ α ^ 2 * U ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hi := hU i
      have hj := hU j
      have h0 : 0 ≤ α * α * histKernel β T i j := mul_nonneg (mul_self_nonneg α) (hK i j)
      have := mul_le_mul hi hj (Real.sqrt_nonneg _) hU0
      have := mul_le_mul_of_nonneg_left this h0
      nlinarith
    have e : (α * √β * U * √F1 / (1 - β)) ^ 2
        = α ^ 2 * U ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j := by
      rw [hKsum, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt hF1_0]
      field_simp
      rw [hF1]; ring
    rw [e]; exact h1
  -- noise term
  set N := ∑ t ∈ range T, α ^ 2 * histKernel β T t t
    * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κt t ^ 2 * (σ / √(b₀ : ℝ)) ^ 2) with hN
  have hNle : N ≤ (α * √β * √(F2 * mm)) ^ 2 := by
    have h1 : N ≤ α ^ 2 * mm * ∑ t ∈ range T, histKernel β T t t := by
      rw [mul_sum]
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
    have e : (α * √β * √(F2 * mm)) ^ 2 = α ^ 2 * mm * ∑ t ∈ range T, histKernel β T t t := by
      rw [hF2_eq, mul_pow, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt (mul_nonneg hF2_0 hmm0)]
      ring
    rw [e]; exact h1
  have hexplicit : ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
      ≤ α ^ 2 * β / 2 * (U * √F1 / (1 - β) + √(F2 * mm)) ^ 2 := by
    refine hmn.trans ?_
    have hsM : √M ≤ α * √β * U * √F1 / (1 - β) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hMle
    have hsN : √N ≤ α * √β * √(F2 * mm) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hNle
    have hsum := add_le_add hsM hsN
    have hsq := pow_le_pow_left₀ (by positivity) hsum 2
    have e : (α * √β * U * √F1 / (1 - β) + α * √β * √(F2 * mm)) ^ 2
        = α ^ 2 * β * (U * √F1 / (1 - β) + √(F2 * mm)) ^ 2 := by
      rw [show α * √β * U * √F1 / (1 - β) + α * √β * √(F2 * mm)
          = (α * √β) * (U * √F1 / (1 - β) + √(F2 * mm)) by ring, mul_pow, mul_pow,
        Real.sq_sqrt hβ0.le]
    rw [e] at hsq
    simp only [hM, hN] at hsq
    linarith
  refine ⟨hexplicit, fun ς hς => ?_, fun W D hW hiter hT θ hθ hroot => ?_⟩
  · -- constant lower bound
    set ς' : ℕ → ℝ := fun t => if t < T then ς else 0 with hς'
    have hς'b : ∀ t, ς' t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ := by
      intro t
      by_cases ht : t < T
      · simp only [hς', ht, ↓reduceIte]; exact hς t ht
      · simp only [hς', ht, ↓reduceIte]
        rw [integral_condExp (ℱ.le t)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact integral_nonneg fun _ => sq_nonneg _
    have hl := explicit_history_lower ℱ hβ0 hβ1 w₀ (fun _ => α) hadapt hu ς' hς'b T
    have hsum : ∑ t ∈ range T, α ^ 2 * β ^ (T - t) * ς' t ^ 2
        = α ^ 2 * ς ^ 2 * (β * ∑ t ∈ range T, β ^ (T - 1 - t)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have htT := mem_range.1 ht
      simp only [hς', htT, ↓reduceIte]
      rw [show T - t = (T - 1 - t) + 1 by omega, pow_succ]
      ring
    have hgeo := ma_weight_sum β T
    rw [hsum] at hl
    have e : (1 - β) / 2 * (α ^ 2 * ς ^ 2 * (β * ∑ t ∈ range T, β ^ (T - 1 - t)))
        = α ^ 2 * β * ((1 - β) * ∑ t ∈ range T, β ^ (T - 1 - t)) * ς ^ 2 / 2 := by ring
    rw [e, hgeo] at hl
    exact hl
  · -- minimum with the diameter and spectral bounds
    refine le_min (le_min hexplicit
      (expected_histMin_le_domain hβ0 hβ1 w₀ (fun _ => α) hu W hW hiter T)) ?_
    exact expected_histMin_le_spectral hβ0 hβ1 w₀ (fun _ => α) hu hG hT hθ hroot

end

end EMA
