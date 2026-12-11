/-
Conditional update fluctuations (appendix B, `prop:tracking_fluctuations`).

Setting: probability space `(Ω, m₀, μ)`, filtration `ℱ : Filtration ℕ m₀` (paper: `(𝓕_t)`), updates
`u_t` that are `𝓕_{t+1}`-strongly measurable and square integrable, deterministic `α_t`, `β`.
`D_t = u_t - E[u_t | 𝓕_t]` and `n_T = ∑_{t<T} α_t β^{T-t} D_t`.

* `integral_inner_fluct_eq_zero` : `E⟪D_s, D_t⟫ = 0` for `s < t` (martingale orthogonality).
* `tracking_fluctuation_second` : `eq:tracking_fluctuation_second`,
  `E‖n_T‖² = ∑_{t<T} α_t² β^{2(T-t)} E‖D_t‖²`.
* `tracking_fluctuation_bounded` : bounded updates alone give
  `E‖n_T‖² ≤ G² ∑_{t<T} α_t² β^{2(T-t)}`.
* `tracking_sampling_bound_of_variance` : `eq:tracking_sampling_bound` from bounded updates and a
  conditional variance bound `E[‖u_t - E[u_t|𝓕_t]‖² | 𝓕_t] ≤ κ_t² σ_t²` (intermediate step).
* `tracking_fluctuations` : `prop:tracking_fluctuations` with the update relation
  `u_t = A_t(s_t, g_t)` required for every outcome; `eq:update_sampling_variance` is derived from
  ass:gradient_variance and ass:update_sensitivity (`update_sampling_variance`), not assumed.
* `tracking_fluctuations_ae` : the same under the paper's almost-sure convention (appendix A:
  "stochastic assumptions and conditional relations hold almost surely"), i.e. `u_t = A_t(s_t, g_t)`
  only `μ`-a.e. This is the registered form of `prop:tracking_fluctuations`; it implies the
  pointwise version.
-/
import EMA.Auxiliary.UpdateSensitivity

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The conditional fluctuation `D_t = u_t - E[u_t | 𝓕_t]`. -/
def fluct (ℱ : MeasureTheory.Filtration ℕ m₀) (μ : Measure Ω) (u : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    E := u t ω - μ[u t | ℱ t] ω

/-- The fluctuation sum `n_T = ∑_{t<T} α_t β^{T-t} (u_t - E[u_t | 𝓕_t])`. -/
def fluctSum (ℱ : MeasureTheory.Filtration ℕ m₀) (μ : Measure Ω) (α : ℕ → ℝ) (β : ℝ)
    (u : ℕ → Ω → E) (T : ℕ) (ω : Ω) : E :=
  ∑ t ∈ range T, (α t * β ^ (T - t)) • fluct ℱ μ u t ω

lemma memLp_fluct [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀) {u : ℕ → Ω → E}
    (hu : ∀ t, MemLp (u t) 2 μ) (t : ℕ) : MemLp (fluct ℱ μ u t) 2 μ :=
  (hu t).sub ((hu t).condExp (by norm_num))

/-- Martingale orthogonality: `E⟪D_s, D_t⟫ = 0` for `s < t`. -/
theorem integral_inner_fluct_eq_zero [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) {s t : ℕ} (hst : s < t) :
    ∫ ω, ⟪fluct ℱ μ u s ω, fluct ℱ μ u t ω⟫ ∂μ = 0 := by
  have hZm : StronglyMeasurable[ℱ t] (fluct ℱ μ u s) := by
    have h1 : StronglyMeasurable[ℱ t] (u s) := (hadapt s).mono (ℱ.mono (by omega))
    have h2 : StronglyMeasurable[ℱ t] (μ[u s | ℱ s]) :=
      (stronglyMeasurable_condExp (m := ℱ s)).mono (ℱ.mono hst.le)
    exact h1.sub h2
  exact integral_inner_centered (ℱ.le t) (memLp_fluct ℱ hu s) hZm.aestronglyMeasurable (hu t)

/-- `eq:tracking_fluctuation_second`: `E‖n_T‖² = ∑_{t<T} α_t² β^{2(T-t)} E‖u_t - E[u_t|𝓕_t]‖²`. -/
theorem tracking_fluctuation_second [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    (α : ℕ → ℝ) (β : ℝ) {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      = ∑ t ∈ range T, α t ^ 2 * β ^ (2 * (T - t)) * ∫ ω, ‖fluct ℱ μ u t ω‖ ^ 2 ∂μ := by
  set c : ℕ → ℝ := fun t => α t * β ^ (T - t) with hc
  set D := fluct ℱ μ u with hD
  have hDL : ∀ t, MemLp (D t) 2 μ := memLp_fluct ℱ hu
  have hexp : (fun ω => ‖fluctSum ℱ μ α β u T ω‖ ^ 2) =
      fun ω => ∑ s ∈ range T, ∑ t ∈ range T, c s * c t * ⟪D s ω, D t ω⟫ := by
    funext ω
    rw [← real_inner_self_eq_norm_sq]
    simp only [fluctSum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [real_inner_comm (D s ω) (D t ω)]
    simp only [hc, hD]
    ring
  have hint : ∀ s t, Integrable (fun ω => c s * c t * ⟪D s ω, D t ω⟫) μ := fun s t =>
    (integrable_inner_of_memLp (hDL s) (hDL t)).const_mul _
  have horth : ∀ s t, s ≠ t → ∫ ω, ⟪D s ω, D t ω⟫ ∂μ = 0 := by
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact integral_inner_fluct_eq_zero ℱ hadapt hu h
    · have := integral_inner_fluct_eq_zero ℱ hadapt hu h
      rw [← this]
      exact integral_congr_ae (ae_of_all _ fun ω => real_inner_comm _ _)
  rw [hexp, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hint s t]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_finsetSum _ fun t _ => hint s t, Finset.sum_eq_single s]
  · rw [integral_const_mul]
    simp_rw [real_inner_self_eq_norm_sq]
    simp only [hc, hD]
    rw [show 2 * (T - s) = (T - s) + (T - s) by ring, pow_add]
    ring
  · intro t _ hts
    rw [integral_const_mul, horth s t (Ne.symm hts), mul_zero]
  · intro h; exact absurd hs h

/-- Bounded updates alone: `E‖n_T‖² ≤ G² ∑_{t<T} α_t² β^{2(T-t)}` (`‖u_t‖ ≤ G` a.e.). -/
theorem tracking_fluctuation_bounded [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    (α : ℕ → ℝ) (β : ℝ) {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ ≤ G ^ 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (2 * (T - t)) := by
  rw [tracking_fluctuation_second ℱ α β hadapt hu T, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 := conditional_variance_identity (m := ℱ t) (ℱ.le t) (hu t)
  have h2 : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
    have : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ ∫ _ω, G ^ 2 ∂μ := by
      refine integral_mono_ae (integrable_norm_sq_of_memLp (hu t)) (integrable_const _) ?_
      filter_upwards [hG t] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    simpa using this
  have h3 : 0 ≤ ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hfl : ∫ ω, ‖fluct ℱ μ u t ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
    simp only [fluct]
    linarith
  calc α t ^ 2 * β ^ (2 * (T - t)) * ∫ ω, ‖fluct ℱ μ u t ω‖ ^ 2 ∂μ
      ≤ α t ^ 2 * β ^ (2 * (T - t)) * G ^ 2 := by
        refine mul_le_mul_of_nonneg_left hfl ?_
        rw [pow_mul]
        positivity
    _ = G ^ 2 * (α t ^ 2 * β ^ (2 * (T - t))) := by ring

/-- `eq:tracking_sampling_bound` from bounded updates (`‖u_t‖ ≤ G` a.e.) and the conditional
variance bound `tr Cov(u_t | 𝓕_t) = E[‖u_t - E[u_t|𝓕_t]‖² | 𝓕_t] ≤ κ_t² σ_t²` a.e.
(`eq:update_sampling_variance`, here a hypothesis):
`E‖n_T‖² ≤ ∑_{t<T} α_t² β^{2(T-t)} min{G², κ_t² σ_t²}`. -/
theorem tracking_sampling_bound_of_variance [IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (κ σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ => κ t ^ 2 * σ t ^ 2) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * β ^ (2 * (T - t)) * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) := by
  rw [tracking_fluctuation_second ℱ α β hadapt hu T]
  refine Finset.sum_le_sum fun t _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by rw [pow_mul]; positivity)
  refine le_min ?_ ?_
  · -- bounded updates
    have h1 := conditional_variance_identity (m := ℱ t) (ℱ.le t) (hu t)
    have h2 : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
      have : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ ∫ _ω, G ^ 2 ∂μ := by
        refine integral_mono_ae (integrable_norm_sq_of_memLp (hu t)) (integrable_const _) ?_
        filter_upwards [hG t] with ω hω
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      simpa using this
    have h3 : 0 ≤ ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simp only [fluct]
    linarith
  · -- conditional variance bound, integrated
    have hi : Integrable (fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2) μ :=
      integrable_norm_sq_of_memLp (memLp_fluct ℱ hu t)
    simp only [fluct]
    rw [← integral_condExp (ℱ.le t)]
    have : ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ
        ≤ ∫ _ω, κ t ^ 2 * σ t ^ 2 ∂μ :=
      integral_mono_ae integrable_condExp (integrable_const _) (hvar t)
    simpa using this

/-- `prop:tracking_fluctuations` (`eq:tracking_sampling_bound`) under the paper's assumptions.
`(Ω, m₀, μ)` is an arbitrary probability space with filtration `ℱ`, `E` a separable real Hilbert
space (paper: `ℝ^d`), and `condLaw (ℱ t) (g t) μ` is the regular conditional distribution of `g_t`
given `𝓕_t` (`condDistrib (g t) id μ`).
* `u_t` is `𝓕_{t+1}`-measurable and square integrable (def:optimization_dynamics; the lemma's
  square-integrability hypothesis);
* ass:bounded_updates: `‖u_t‖ ≤ G` (almost surely);
* ass:gradient_variance: `g_t` square integrable and `E[‖g_t - E[g_t|𝓕_t]‖² | 𝓕_t] ≤ σ_t²`;
* ass:update_sensitivity: `u_t = A_t(s_t, g_t)` with jointly measurable `A_t`, `𝓕_t`-measurable
  optimizer state `s_t` (values in any measurable space `S_t`), and for a.e. `ω`,
  `A_t(s_t ω, ·)` is `κ_t`-Lipschitz on the conditional support of `g_t`.
Then `E‖n_T‖² ≤ ∑_{t<T} α_t² β^{2(T-t)} min{G², κ_t² σ_t²}` for every `T`. -/
theorem tracking_fluctuations [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℝ) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ)
    (σ : ℕ → ℝ) (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * β ^ (2 * (T - t)) * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) := by
  refine tracking_sampling_bound_of_variance ℱ α β hadapt hu hG κ σ (fun t => ?_) T
  have hu_eq : u t = fun ω => A t (s t ω, g t ω) := funext (hupd t)
  have huL : MemLp (fun ω => A t (s t ω, g t ω)) 2 μ := hu_eq ▸ hu t
  rw [hu_eq]
  exact update_sampling_variance (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) huL (hκ t) (hsens t)
    (hvar t)

/-- `prop:tracking_fluctuations` (`eq:tracking_sampling_bound`) under the paper's almost-sure
convention: identical to `tracking_fluctuations` except that the update relation of
ass:update_sensitivity, `u_t = A_t(s_t, g_t)`, is only required `μ`-almost surely for each `t`.
ass:bounded_updates, ass:gradient_variance and the conditional-support Lipschitz condition are
almost-sure as before. -/
theorem tracking_fluctuations_ae [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℝ) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ)
    (σ : ℕ → ℝ) (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t, u t =ᵐ[μ] fun ω => A t (s t ω, g t ω))
    (κ : ℕ → ℝ) (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * β ^ (2 * (T - t)) * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) :=
  tracking_sampling_bound_of_variance ℱ α β hadapt hu hG κ σ (fun t =>
    update_sampling_variance_ae (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) (hu t) (hupd t) (hκ t)
      (hsens t) (hvar t)) T

end

end EMA
