/-
Conditional update fluctuations for a general schedule `β : ℕ → ℝ`
(Theorem C.2, equations (C.13) and (C.20)).
-/
import EMA.Auxiliary.UpdateSensitivity
import EMA.Foundations.Weights

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The update innovation `ε_t = u_t - E[u_t | 𝓕_t]`. -/
def fluct (ℱ : MeasureTheory.Filtration ℕ m₀) (μ : Measure Ω) (u : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    E := u t ω - μ[u t | ℱ t] ω

/-- The fluctuation sum `n_T = ∑_{t<T} α_t β_{t:T} (u_t - E[u_t | 𝓕_t])`. -/
def fluctSum (ℱ : MeasureTheory.Filtration ℕ m₀) (μ : Measure Ω) (α : ℕ → ℝ) (β : ℕ → ℝ)
    (u : ℕ → Ω → E) (T : ℕ) (ω : Ω) : E :=
  ∑ t ∈ range T, (α t * retProd β t T) • fluct ℱ μ u t ω

lemma memLp_fluct [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀) {u : ℕ → Ω → E}
    (hu : ∀ t, MemLp (u t) 2 μ) (t : ℕ) : MemLp (fluct ℱ μ u t) 2 μ :=
  (hu t).sub ((hu t).condExp (by norm_num))

/-- Martingale orthogonality: `E⟪ε_s, ε_t⟫ = 0` for `s < t`. -/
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

/-- `eq:tracking_fluctuation_second`: `E‖n_T‖² = ∑_{t<T} α_t² β_{t:T}² E‖u_t - E[u_t|𝓕_t]‖²`. -/
theorem tracking_fluctuation_second [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    (α : ℕ → ℝ) (β : ℕ → ℝ) {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      = ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 * ∫ ω, ‖fluct ℱ μ u t ω‖ ^ 2 ∂μ := by
  set c : ℕ → ℝ := fun t => α t * retProd β t T with hc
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
    ring
  · intro t _ hts
    rw [integral_const_mul, horth s t (Ne.symm hts), mul_zero]
  · intro h; exact absurd hs h

theorem tracking_fluctuation_bounded [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    (α : ℕ → ℝ) (β : ℕ → ℝ) {u : ℕ → Ω → E} (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ ≤ G ^ 2 * ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 := by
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
  calc α t ^ 2 * retProd β t T ^ 2 * ∫ ω, ‖fluct ℱ μ u t ω‖ ^ 2 ∂μ
      ≤ α t ^ 2 * retProd β t T ^ 2 * G ^ 2 := by
        refine mul_le_mul_of_nonneg_left hfl ?_
        positivity
    _ = G ^ 2 * (α t ^ 2 * retProd β t T ^ 2) := by ring

theorem tracking_sampling_bound_of_variance [IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (κ σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ => κ t ^ 2 * σ t ^ 2) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) := by
  rw [tracking_fluctuation_second ℱ α β hadapt hu T]
  refine Finset.sum_le_sum fun t _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_min ?_ ?_
  · have h1 := conditional_variance_identity (m := ℱ t) (ℱ.le t) (hu t)
    have h2 : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
      have : ∫ ω, ‖u t ω‖ ^ 2 ∂μ ≤ ∫ _ω, G ^ 2 ∂μ := by
        refine integral_mono_ae (integrable_norm_sq_of_memLp (hu t)) (integrable_const _) ?_
        filter_upwards [hG t] with ω hω
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      simpa using this
    have h3 : 0 ≤ ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simp only [fluct]
    linarith
  · have hi : Integrable (fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2) μ :=
      integrable_norm_sq_of_memLp (memLp_fluct ℱ hu t)
    simp only [fluct]
    rw [← integral_condExp (ℱ.le t)]
    have : ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ
        ≤ ∫ _ω, κ t ^ 2 * σ t ^ 2 ∂μ :=
      integral_mono_ae integrable_condExp (integrable_const _) (hvar t)
    simpa using this

theorem tracking_fluctuations [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℕ → ℝ) {u g : ℕ → Ω → E}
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
      ≤ ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) := by
  refine tracking_sampling_bound_of_variance ℱ α β hadapt hu hG κ σ (fun t => ?_) T
  have hu_eq : u t = fun ω => A t (s t ω, g t ω) := funext (hupd t)
  have huL : MemLp (fun ω => A t (s t ω, g t ω)) 2 μ := hu_eq ▸ hu t
  rw [hu_eq]
  exact update_sampling_variance (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) huL (hκ t) (hsens t)
    (hvar t)

theorem tracking_fluctuations_ae [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℕ → ℝ) {u g : ℕ → Ω → E}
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
      ≤ ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 * min (G ^ 2) (κ t ^ 2 * σ t ^ 2) :=
  tracking_sampling_bound_of_variance ℱ α β hadapt hu hG κ σ (fun t =>
    update_sampling_variance_ae (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) (hu t) (hupd t) (hκ t)
      (hsens t) (hvar t)) T

/-- The conditional variance bound retaining the conditional mean term in (C.20). -/
theorem tracking_sampling_bound_sharp_of_variance [IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α β : ℕ → ℝ) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (κ σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ => κ t ^ 2 * σ t ^ 2) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 *
          ∫ ω, min (G ^ 2 - ‖μ[u t | ℱ t] ω‖ ^ 2) (κ t ^ 2 * σ t ^ 2) ∂μ := by
  rw [tracking_fluctuation_second ℱ α β hadapt hu T]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : MemLp (μ[u t | ℱ t]) 2 μ := (hu t).condExp (by norm_num)
  have hzero : MemLp (fun _ : Ω => (0 : E)) 2 μ := MemLp.zero
  have hdec := conditional_quadratic_decomposition (ℱ.le t) (hu t) hzero
    (stronglyMeasurable_const : StronglyMeasurable[ℱ t] (fun _ : Ω => (0 : E)))
  simp only [sub_zero] at hdec
  have hmono := condExp_mono (m := ℱ t) (integrable_norm_sq_of_memLp (hu t))
    (integrable_const (G ^ 2) : Integrable (fun _ : Ω => G ^ 2) μ)
    ((hG t).mono fun ω hω => pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hconst : μ[(fun _ : Ω => G ^ 2) | ℱ t] = fun _ : Ω => G ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le t) stronglyMeasurable_const (integrable_const _)
  rw [hconst] at hmono
  have hmin : μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω => min (G ^ 2 - ‖μ[u t | ℱ t] ω‖ ^ 2) (κ t ^ 2 * σ t ^ 2) := by
    filter_upwards [hdec, hmono, hvar t] with ω hd hm hv
    exact le_min (by linarith) hv
  have iA : Integrable (fun ω => G ^ 2 - ‖μ[u t | ℱ t] ω‖ ^ 2) μ :=
    (integrable_const _).sub (integrable_norm_sq_of_memLp hc)
  have iB : Integrable (fun _ : Ω => κ t ^ 2 * σ t ^ 2) μ := integrable_const _
  have iMin : Integrable (fun ω => min (G ^ 2 - ‖μ[u t | ℱ t] ω‖ ^ 2)
      (κ t ^ 2 * σ t ^ 2)) μ := by
    first
    | exact iA.min iB
    | have hI := ((iA.add iB).sub (iA.sub iB).abs).const_mul (1 / 2 : ℝ)
      refine hI.congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      rcases le_total (G ^ 2 - ‖μ[u t | ℱ t] ω‖ ^ 2) (κ t ^ 2 * σ t ^ 2) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
  simp only [fluct]
  rw [← integral_condExp (ℱ.le t)]
  exact integral_mono_ae integrable_condExp iMin hmin

/-- Equation (C.20), with the update sensitivity hypothesis stated almost everywhere. -/
theorem tracking_fluctuations_sharp_ae [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α β : ℕ → ℝ) {u g : ℕ → Ω → E}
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
      ≤ ∑ t ∈ range T, α t ^ 2 * retProd β t T ^ 2 *
          ∫ ω, min (G ^ 2 - ‖μ[u t | ℱ t] ω‖ ^ 2) (κ t ^ 2 * σ t ^ 2) ∂μ :=
  tracking_sampling_bound_sharp_of_variance ℱ α β hadapt hu hG κ σ (fun t =>
    update_sampling_variance_ae (ℱ.le t) (hs t) (hA t) (hg t) (hgL t) (hu t) (hupd t) (hκ t)
      (hsens t) (hvar t)) T

end

end EMA
