/-
`thm:correlation_stability` (appendix E, "Conditional temporal moments"): the two moment bounds
`eq:retained_conditional_moment` and `eq:correlation_stability`.

Setting: finite measure space `(Ω, m₀, μ)`, sub-σ-algebra `m ≤ m₀` (paper: `𝒢`), complete real
inner product space `E` (paper: real Hilbert space), weights `q_{T,t} = weight β T t` with
`0 ≤ β ≤ 1`, `χ_T(β,r) = chiT β r T`.

* `retained_conditional_moment` : `eq:retained_conditional_moment`.
* `correlation_stability_bound` : `eq:correlation_stability`.
-/
import EMA.Auxiliary.ConditionalMoments
import EMA.Generalization.CorrelationKernel

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

private lemma sum_Icc_one_eq_sum_range_cs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ) :
    ∑ t ∈ Icc 1 T, f t = ∑ t ∈ range T, f (t + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- `∑_{t=1}^T q_{T,t} = 1 - β^T` (written over `t < T` as `t + 1`). -/
lemma sum_weight_succ (β : ℝ) (T : ℕ) :
    ∑ t ∈ range T, weight β T (t + 1) = 1 - β ^ T := by
  have h := weight_sum β T
  rw [sum_range_succ', weight_zero_right] at h
  linarith

variable {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `eq:retained_conditional_moment`. Square-integrable `X_0, …, X_T` with `X_0 = E[X_0|𝒢]` a.s.,
`|E⟪X_s - E[X_s|𝒢], X_t - E[X_t|𝒢]⟫| ≤ v r^{|s-t|}` for `1 ≤ s,t ≤ T`, `v ≥ 0`, `0 ≤ r < 1`,
square-integrable `𝒢`-measurable `y`:
`E‖∑_t q_{T,t} X_t - y‖² ≤ E‖∑_t q_{T,t} E[X_t|𝒢] - y‖² + v χ_T(β,r)`. -/
theorem retained_conditional_moment [IsFiniteMeasure μ] (hm : m ≤ m₀) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {v r : ℝ} (_hv : 0 ≤ v) (_hr0 : 0 ≤ r) (_hr1 : r < 1) (T : ℕ)
    {X : ℕ → Ω → E} (hX : ∀ t ≤ T, MemLp (X t) 2 μ) (hX0 : X 0 =ᵐ[μ] μ[X 0 | m])
    (hcov : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ|
        ≤ v * r ^ (Int.natAbs ((s : ℤ) - t)))
    {y : Ω → E} (hy : MemLp y 2 μ) (hym : StronglyMeasurable[m] y) :
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • X t ω - y ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • μ[X t | m] ω - y ω‖ ^ 2 ∂μ
        + v * chiT β r T := by
  rw [conditional_weighted_moment hm (weight β T) T hX hy hym]
  gcongr
  set C : ℕ → ℕ → ℝ := fun s t => ∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ
    with hCdef
  have hD0 : (fun ω => X 0 ω - μ[X 0 | m] ω) =ᵐ[μ] 0 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  have hC0l : ∀ t, C 0 t = 0 := by
    intro t
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hD0] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω, inner_zero_left]
  have hC0r : ∀ s, C s 0 = 0 := by
    intro s
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hD0] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω, inner_zero_right]
  -- drop the `s = 0` and `t = 0` terms
  have hdrop : ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1), weight β T s * weight β T t * C s t
      = ∑ s ∈ range T, ∑ t ∈ range T, weight β T (s + 1) * weight β T (t + 1)
          * C (s + 1) (t + 1) := by
    rw [sum_range_succ']
    simp only [hC0l, mul_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_range_succ']
    simp [hC0r]
  have hchi : v * chiT β r T = ∑ s ∈ range T, ∑ t ∈ range T,
      weight β T (s + 1) * weight β T (t + 1)
        * (v * r ^ (Int.natAbs (((s + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)))) := by
    rw [← weighted_chiT, sum_Icc_one_eq_sum_range_cs, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_Icc_one_eq_sum_range_cs, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    ring
  rw [hdrop, hchi]
  refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
  have hs' := mem_range.mp hs
  have ht' := mem_range.mp ht
  have hw : 0 ≤ weight β T (s + 1) * weight β T (t + 1) :=
    mul_nonneg (weight_nonneg hβ0 hβ1 _ _) (weight_nonneg hβ0 hβ1 _ _)
  refine mul_le_mul_of_nonneg_left ?_ hw
  exact (le_abs_self _).trans (hcov (s + 1) (t + 1) (by omega) (by omega) (by omega) (by omega))

/-- Equality case of `eq:retained_conditional_moment`: if the covariances are exactly
`v r^{|s-t|}` for `1 ≤ s,t ≤ T`, then
`E‖∑_t q_{T,t} X_t - y‖² = E‖∑_t q_{T,t} E[X_t|𝒢] - y‖² + v χ_T(β,r)`. -/
theorem retained_conditional_moment_eq [IsFiniteMeasure μ] (hm : m ≤ m₀) (β v r : ℝ) (T : ℕ)
    {X : ℕ → Ω → E} (hX : ∀ t ≤ T, MemLp (X t) 2 μ) (hX0 : X 0 =ᵐ[μ] μ[X 0 | m])
    (hcov : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      ∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ
        = v * r ^ (Int.natAbs ((s : ℤ) - t)))
    {y : Ω → E} (hy : MemLp y 2 μ) (hym : StronglyMeasurable[m] y) :
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • X t ω - y ω‖ ^ 2 ∂μ
      = ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • μ[X t | m] ω - y ω‖ ^ 2 ∂μ
        + v * chiT β r T := by
  rw [conditional_weighted_moment hm (weight β T) T hX hy hym]
  congr 1
  set C : ℕ → ℕ → ℝ := fun s t => ∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ
    with hCdef
  have hD0 : (fun ω => X 0 ω - μ[X 0 | m] ω) =ᵐ[μ] 0 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  have hC0l : ∀ t, C 0 t = 0 := by
    intro t
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hD0] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω, inner_zero_left]
  have hC0r : ∀ s, C s 0 = 0 := by
    intro s
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hD0] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω, inner_zero_right]
  have hdrop : ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1), weight β T s * weight β T t * C s t
      = ∑ s ∈ range T, ∑ t ∈ range T, weight β T (s + 1) * weight β T (t + 1)
          * C (s + 1) (t + 1) := by
    rw [sum_range_succ']
    simp only [hC0l, mul_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_range_succ']
    simp [hC0r]
  rw [hdrop, ← weighted_chiT, sum_Icc_one_eq_sum_range_cs, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_Icc_one_eq_sum_range_cs, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hs' := mem_range.mp hs
  have ht' := mem_range.mp ht
  rw [hCdef]
  simp only
  rw [hcov (s + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)]
  ring

/-- `eq:correlation_stability`. With `X_0 = 0` a.s., `(E‖E[X_t|𝒢]‖²)^{1/2} ≤ ζ/N` for
`1 ≤ t ≤ T`, and covariance bound `v r^{|s-t|}/N` (`N > 0`),
`E‖∑_t q_{T,t} X_t‖² ≤ ζ²/N² (1-β^T)² + (v/N) χ_T(β,r)`. -/
theorem correlation_stability_bound [IsFiniteMeasure μ] (hm : m ≤ m₀) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {v r ζ N : ℝ} (hv : 0 ≤ v) (hr0 : 0 ≤ r) (hr1 : r < 1) (hN : 0 < N) (T : ℕ)
    {X : ℕ → Ω → E} (hX : ∀ t ≤ T, MemLp (X t) 2 μ) (hX0 : X 0 =ᵐ[μ] 0)
    (hmean : ∀ t, 1 ≤ t → t ≤ T → √(∫ ω, ‖μ[X t | m] ω‖ ^ 2 ∂μ) ≤ ζ / N)
    (hcov : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ|
        ≤ v * r ^ (Int.natAbs ((s : ℤ) - t)) / N) :
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • X t ω‖ ^ 2 ∂μ
      ≤ ζ ^ 2 / N ^ 2 * (1 - β ^ T) ^ 2 + v / N * chiT β r T := by
  have hc0 : μ[X 0 | m] =ᵐ[μ] 0 := by
    have := condExp_congr_ae (m := m) hX0
    rw [condExp_zero] at this
    exact this
  have hX0' : X 0 =ᵐ[μ] μ[X 0 | m] := by
    filter_upwards [hX0, hc0] with ω h1 h2
    rw [h1, h2]
  have hcov' : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ|
        ≤ v / N * r ^ (Int.natAbs ((s : ℤ) - t)) := by
    intro s t h1 h2 h3 h4
    rw [div_mul_eq_mul_div]
    exact hcov s t h1 h2 h3 h4
  have h0 : MemLp (fun _ : Ω => (0 : E)) 2 μ := MemLp.zero
  have hmain := retained_conditional_moment hm hβ0 hβ1 (div_nonneg hv hN.le) hr0 hr1 T hX hX0'
    hcov' h0 stronglyMeasurable_const
  simp only [sub_zero] at hmain
  refine hmain.trans (add_le_add_left ?_ _)
  -- Minkowski for the conditional means
  have hcm : ∀ t ∈ range (T + 1), MemLp (μ[X t | m]) 2 μ := fun t ht =>
    (hX t (Nat.lt_succ_iff.mp (mem_range.mp ht))).condExp (by norm_num)
  have hmink := integral_norm_sum_sq_le (μ := μ) (range (T + 1)) (weight β T)
    (fun t _ => weight_nonneg hβ0 hβ1 T t) hcm
  refine hmink.trans ?_
  have hσ0 : √(∫ ω, ‖μ[X 0 | m] ω‖ ^ 2 ∂μ) = 0 := by
    rw [integral_eq_zero_of_ae]
    · simp
    · filter_upwards [hc0] with ω hω
      simp [hω]
  have hsum : ∑ t ∈ range (T + 1), weight β T t * √(∫ ω, ‖μ[X t | m] ω‖ ^ 2 ∂μ)
      = ∑ t ∈ range T, weight β T (t + 1) * √(∫ ω, ‖μ[X (t + 1) | m] ω‖ ^ 2 ∂μ) := by
    rw [sum_range_succ', hσ0, mul_zero, add_zero]
  rw [hsum]
  have hnn : 0 ≤ ∑ t ∈ range T, weight β T (t + 1) * √(∫ ω, ‖μ[X (t + 1) | m] ω‖ ^ 2 ∂μ) :=
    sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 _ _) (Real.sqrt_nonneg _)
  have hle : ∑ t ∈ range T, weight β T (t + 1) * √(∫ ω, ‖μ[X (t + 1) | m] ω‖ ^ 2 ∂μ)
      ≤ ζ / N * (1 - β ^ T) := by
    rw [← sum_weight_succ, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have := hmean (t + 1) (by omega) (by have := mem_range.mp ht; omega)
    rw [mul_comm (ζ / N)]
    exact mul_le_mul_of_nonneg_left this (weight_nonneg hβ0 hβ1 _ _)
  calc (∑ t ∈ range T, weight β T (t + 1) * √(∫ ω, ‖μ[X (t + 1) | m] ω‖ ^ 2 ∂μ)) ^ 2
      ≤ (ζ / N * (1 - β ^ T)) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = ζ ^ 2 / N ^ 2 * (1 - β ^ T) ^ 2 := by ring

end

end EMA
