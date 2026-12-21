/-
Second-moment part of `thm:sample_propagation` (the response recursion in Theorem D.5,
`eq:response_second_moment`, `eq:temporal_stability`).

Fixed replaced index (suppressed). `(Ω, m₀, μ)` is a probability space with filtration `𝒢`
(`𝒢_t` contains the paired histories and both datasets), `W` a real Hilbert space (paper `ℝ^d`).
`d_{t+1} = B_t d_t + ζ_t + η_t`, `d_0 = 0`, with deterministic `B_t`, `𝒢_0`-measurable `ζ_t`,
and square-integrable `𝒢_{t+1}`-measurable `η_t` with `E[η_t | 𝒢_t] = 0`.

* `propg B s t` : the propagator `B_{t-1} ⋯ B_{s+1}` (later times on the left, empty product `I`).
* `response_expansion` : `d_t = ∑_{s<t} B_{t-1}⋯B_{s+1}(ζ_s + η_s)`.
* `ema_response_expansion` : `d̃_T = ∑_{s<T} R_s(ζ_s + η_s)`, `R_s = ∑_{t=s+1}^T q_{T,t} B_{t-1}⋯B_{s+1}`.
* `norm_responseOp_le` : `‖R_s‖ ≤ h_{T-1-s}` when `‖B_t‖ ≤ r`.
* `temporal_stability` : `E‖d̃_T‖² ≤ ζ²(∑_{k<T} h_k)²/N² + (v/N) ∑_{k<T} h_k²`.
-/
import EMA.Generalization.SamplePropagation
import Shared.ConditionalMoments

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

section Deterministic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Propagator `Φ(t, s) = B_{t-1} ∘ ⋯ ∘ B_{s+1}` (meaningful for `s < t`; `Φ(s+1, s) = I`). -/
def propg (B : ℕ → W →L[ℝ] W) (s : ℕ) : ℕ → (W →L[ℝ] W)
  | 0 => ContinuousLinearMap.id ℝ W
  | t + 1 => if s < t then (B t).comp (propg B s t) else ContinuousLinearMap.id ℝ W

lemma propg_succ_of_lt (B : ℕ → W →L[ℝ] W) {s t : ℕ} (h : s < t) :
    propg B s (t + 1) = (B t).comp (propg B s t) := by
  simp [propg, h]

lemma propg_succ_self (B : ℕ → W →L[ℝ] W) (s : ℕ) :
    propg B s (s + 1) = ContinuousLinearMap.id ℝ W := by
  simp [propg]

/-- the response recursion in Theorem D.5 unrolled: `d_t = ∑_{s<t} Φ(t,s) x_s` when `d_0 = 0` and
`d_{t+1} = B_t d_t + x_t`. -/
theorem response_expansion (B : ℕ → W →L[ℝ] W) (x d : ℕ → W) (hd0 : d 0 = 0)
    (hrec : ∀ t, d (t + 1) = B t (d t) + x t) (t : ℕ) :
    d t = ∑ s ∈ range t, propg B s t (x s) := by
  induction t with
  | zero => simp [hd0]
  | succ t ih =>
    rw [hrec, ih, map_sum, sum_range_succ, propg_succ_self, ContinuousLinearMap.id_apply]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [propg_succ_of_lt B (mem_range.mp hs), ContinuousLinearMap.comp_apply]

/-- `‖Φ(t, s)‖ ≤ r^{t-1-s}` for `s < t` when `‖B_j‖ ≤ r` for all `j`. -/
lemma norm_propg_le (B : ℕ → W →L[ℝ] W) {r : ℝ} (hB : ∀ j, ‖B j‖ ≤ r) {s t : ℕ} (h : s < t) :
    ‖propg B s t‖ ≤ r ^ (t - 1 - s) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hB 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction k with
  | zero =>
    rw [show s + 0 + 1 = s + 1 by rfl, propg_succ_self, show s + 1 - 1 - s = 0 by omega, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [show s + (k + 1) + 1 = (s + k + 1) + 1 by ring, propg_succ_of_lt B (by omega)]
    calc ‖(B (s + k + 1)).comp (propg B s (s + k + 1))‖
        ≤ ‖B (s + k + 1)‖ * ‖propg B s (s + k + 1)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ r * r ^ (s + k + 1 - 1 - s) :=
          mul_le_mul (hB _) (ih (by omega)) (norm_nonneg _) hr
      _ = r ^ (s + k + 1 + 1 - 1 - s) := by
          rw [← pow_succ', show s + k + 1 + 1 - 1 - s = s + k + 1 - 1 - s + 1 by omega]

/-- Response operator `R_s = ∑_{t=s+1}^T q_{T,t} Φ(t, s)`. -/
def responseOp (β : ℝ) (B : ℕ → W →L[ℝ] W) (T s : ℕ) : W →L[ℝ] W :=
  ∑ t ∈ Ioc s T, weight β T t • propg B s t

/-- `d̃_T = ∑_{s<T} R_s x_s` (with `d_0 = 0`). -/
theorem ema_response_expansion (β : ℝ) (B : ℕ → W →L[ℝ] W) (x d : ℕ → W) (hd0 : d 0 = 0)
    (hrec : ∀ t, d (t + 1) = B t (d t) + x t) (T : ℕ) :
    ema β d T = ∑ s ∈ range T, responseOp β B T s (x s) := by
  rw [ema_eq_weighted]
  simp_rw [response_expansion B x d hd0 hrec, smul_sum]
  rw [Finset.sum_comm' (t' := range T) (s' := fun s => Ioc s T)]
  · refine sum_congr rfl fun s _ => ?_
    simp only [responseOp, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  · intro t s
    simp only [mem_range, mem_Ioc]
    omega

/-- `‖R_s‖ ≤ h_{T-1-s}`. -/
lemma norm_responseOp_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (B : ℕ → W →L[ℝ] W) {r : ℝ}
    (hB : ∀ j, ‖B j‖ ≤ r) {T s : ℕ} (hs : s < T) :
    ‖responseOp β B T s‖ ≤ responseKernel β r (T - 1 - s) := by
  rw [← responseKernel_eq_Ioc β r hs, responseOp]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hβ0 hβ1 T t)]
  exact mul_le_mul_of_nonneg_left (norm_propg_le B hB (mem_Ioc.mp ht).1)
    (weight_nonneg hβ0 hβ1 T t)

end Deterministic

section Stochastic

variable {Ω W : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Martingale-difference orthogonality: `E⟨Y, R η⟩ = 0` if `Y` is `𝒢_k`-measurable and square
integrable, `R` is a fixed operator and `E[η | 𝒢_k] = 0`. -/
lemma integral_inner_op_mart [IsFiniteMeasure μ] (𝒢 : Filtration ℕ m₀) {Y η : Ω → W} {k : ℕ}
    (hY : MemLp Y 2 μ) (hYm : StronglyMeasurable[𝒢 k] Y) (hη : MemLp η 2 μ)
    (hmart : μ[η | 𝒢 k] =ᵐ[μ] 0) (R : W →L[ℝ] W) :
    ∫ ω, ⟪Y ω, R (η ω)⟫ ∂μ = 0 := by
  have hadj : ∀ ω, ⟪Y ω, R (η ω)⟫ = ⟪(ContinuousLinearMap.adjoint R) (Y ω), η ω⟫ :=
    fun ω => (ContinuousLinearMap.adjoint_inner_left R (η ω) (Y ω)).symm
  simp_rw [hadj]
  have hZ : MemLp (fun ω => (ContinuousLinearMap.adjoint R) (Y ω)) 2 μ :=
    hY.continuousLinearMap_comp _
  have hZm : StronglyMeasurable[𝒢 k] (fun ω => (ContinuousLinearMap.adjoint R) (Y ω)) :=
    (ContinuousLinearMap.adjoint R).continuous.comp_stronglyMeasurable hYm
  have h := integral_inner_centered (𝒢.le k) hZ hZm.aestronglyMeasurable hη (μ := μ)
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hmart] with ω hω
  rw [hω, Pi.zero_apply, sub_zero]

/-- **`thm:sample_propagation`, second-moment bound `eq:temporal_stability`.**

Hypotheses: probability space with filtration `𝒢`; `0 ≤ β ≤ 1`; deterministic operators `B_t`
with `‖B_t‖_op ≤ r` (`r < 1` as in the paper; not needed for the bound); `d_0 = 0` and
`d_{t+1} = B_t d_t + ζ_t + η_t` pathwise; `ζ_t` `𝒢_0`-strongly measurable with `‖ζ_t‖ ≤ ζ/N`
a.s.; `η_t` square integrable, `𝒢_{t+1}`-strongly measurable, `E[η_t | 𝒢_t] = 0` a.s.,
`E‖η_t‖² ≤ v/N`; `ζ, v ≥ 0`. Conclusion:
`E‖d̃_T‖² ≤ ζ² (∑_{k<T} h_k)² / N² + (v/N) ∑_{k<T} h_k²` for every `T`. -/
theorem temporal_stability [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ m₀) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (B : ℕ → W →L[ℝ] W) {r : ℝ} (hB : ∀ t, ‖B t‖ ≤ r)
    (_hr1 : r < 1) (d ζv η : ℕ → Ω → W) (hd0 : ∀ ω, d 0 ω = 0)
    (hrec : ∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω)
    (hζm : ∀ t, StronglyMeasurable[𝒢 0] (ζv t)) {ζ v : ℝ} {N : ℕ} (hζ : 0 ≤ ζ) (_hv : 0 ≤ v)
    (hζb : ∀ t, ∀ᵐ ω ∂μ, ‖ζv t ω‖ ≤ ζ / N)
    (hηm : ∀ t, StronglyMeasurable[𝒢 (t + 1)] (η t)) (hηL : ∀ t, MemLp (η t) 2 μ)
    (hmart : ∀ t, μ[η t | 𝒢 t] =ᵐ[μ] 0) (hηv : ∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂μ ≤ v / N) (T : ℕ) :
    ∫ ω, ‖ema β (fun t => d t ω) T‖ ^ 2 ∂μ
      ≤ ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2
        + v / N * ∑ k ∈ range T, responseKernel β r k ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hB 0)
  set R := responseOp β B T with hR
  have hRn : ∀ s ∈ range T, ‖R s‖ ≤ responseKernel β r (T - 1 - s) := fun s hs =>
    norm_responseOp_le hβ0 hβ1 B hB (mem_range.mp hs)
  have hh0 : ∀ k, 0 ≤ responseKernel β r k := responseKernel_nonneg hβ0 hβ1 hr0
  -- pathwise decomposition `d̃_T = Z + M`
  have hdec : ∀ ω, ema β (fun t => d t ω) T
      = ∑ s ∈ range T, R s (ζv s ω) + ∑ s ∈ range T, R s (η s ω) := by
    intro ω
    rw [ema_response_expansion β B (fun t => ζv t ω + η t ω) (fun t => d t ω) (hd0 ω)
      (fun t => by rw [hrec, add_assoc]) T, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => map_add _ _ _
  -- square integrability
  have hζL : ∀ s, MemLp (ζv s) 2 μ := fun s =>
    MemLp.of_bound ((hζm s).mono (𝒢.le 0)).aestronglyMeasurable _ (hζb s)
  have hRζL : ∀ s, MemLp (fun ω => R s (ζv s ω)) 2 μ := fun s => (hζL s).continuousLinearMap_comp _
  have hRηL : ∀ s, MemLp (fun ω => R s (η s ω)) 2 μ := fun s => (hηL s).continuousLinearMap_comp _
  have hZL : MemLp (fun ω => ∑ s ∈ range T, R s (ζv s ω)) 2 μ :=
    memLp_finsetSum _ fun s _ => hRζL s
  have hML : MemLp (fun ω => ∑ s ∈ range T, R s (η s ω)) 2 μ :=
    memLp_finsetSum _ fun s _ => hRηL s
  have hZm : StronglyMeasurable[𝒢 0] (fun ω => ∑ s ∈ range T, R s (ζv s ω)) :=
    Finset.stronglyMeasurable_fun_sum _ fun s _ => (R s).continuous.comp_stronglyMeasurable (hζm s)
  -- cross term `E⟨Z, M⟩ = 0`
  have hcross : ∫ ω, ⟪∑ s ∈ range T, R s (ζv s ω), ∑ s ∈ range T, R s (η s ω)⟫ ∂μ = 0 := by
    simp_rw [inner_sum]
    rw [integral_finsetSum _ fun s _ => integrable_inner_of_memLp hZL (hRηL s)]
    refine sum_eq_zero fun s _ => ?_
    exact integral_inner_op_mart 𝒢 hZL (hZm.mono (𝒢.mono (Nat.zero_le s))) (hηL s) (hmart s) (R s)
  -- `E‖M‖² = ∑_s E‖R_s η_s‖²`
  have hpair : ∀ s j, s < j → ∫ ω, ⟪R s (η s ω), R j (η j ω)⟫ ∂μ = 0 := by
    intro s j hsj
    have hm : StronglyMeasurable[𝒢 j] (fun ω => R s (η s ω)) :=
      (R s).continuous.comp_stronglyMeasurable ((hηm s).mono (𝒢.mono (by omega)))
    exact integral_inner_op_mart 𝒢 (hRηL s) hm (hηL j) (hmart j) (R j)
  have hM2 : ∫ ω, ‖∑ s ∈ range T, R s (η s ω)‖ ^ 2 ∂μ
      = ∑ s ∈ range T, ∫ ω, ‖R s (η s ω)‖ ^ 2 ∂μ := by
    have hexp : ∀ ω, ‖∑ s ∈ range T, R s (η s ω)‖ ^ 2
        = ∑ s ∈ range T, ∑ j ∈ range T, ⟪R s (η s ω), R j (η j ω)⟫ := by
      intro ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact sum_congr rfl fun s _ => inner_sum _ _ _
    simp_rw [hexp]
    have hI : ∀ s ∈ range T, Integrable (fun ω => ∑ j ∈ range T,
        ⟪R s (η s ω), R j (η j ω)⟫) μ := fun s _ =>
      integrable_finsetSum _ fun j _ => integrable_inner_of_memLp (hRηL s) (hRηL j)
    rw [integral_finsetSum _ hI]
    refine sum_congr rfl fun s hs => ?_
    rw [integral_finsetSum _ fun j _ => integrable_inner_of_memLp (hRηL s) (hRηL j),
      sum_eq_single s]
    · simp_rw [real_inner_self_eq_norm_sq]
    · intro j _ hjs
      rcases lt_or_gt_of_ne hjs with h | h
      · have := hpair j s h
        rw [← this]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
      · exact hpair s j h
    · intro h; exact absurd hs h
  -- the two bounds
  have hZb : ∀ᵐ ω ∂μ, ‖∑ s ∈ range T, R s (ζv s ω)‖
      ≤ ∑ s ∈ range T, responseKernel β r (T - 1 - s) * (ζ / N) := by
    have hall : ∀ᵐ ω ∂μ, ∀ s ∈ range T, ‖ζv s ω‖ ≤ ζ / N := by
      exact (Filter.eventually_all_finset (range T)).2 fun s _ => hζb s
    filter_upwards [hall] with ω hω
    refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
    refine ((R s).le_opNorm _).trans ?_
    exact mul_le_mul (hRn s hs) (hω s hs) (norm_nonneg _) (hh0 _)
  have hsumnn : 0 ≤ ∑ s ∈ range T, responseKernel β r (T - 1 - s) * (ζ / N) :=
    sum_nonneg fun s _ => mul_nonneg (hh0 _) (div_nonneg hζ (Nat.cast_nonneg N))
  have hZ2 : ∫ ω, ‖∑ s ∈ range T, R s (ζv s ω)‖ ^ 2 ∂μ
      ≤ (∑ s ∈ range T, responseKernel β r (T - 1 - s) * (ζ / N)) ^ 2 := by
    have := integral_mono_ae (hZL.integrable_norm_pow (by norm_num)) (integrable_const _)
      (hZb.mono fun ω hω => pow_le_pow_left₀ (norm_nonneg _) hω 2)
    simpa using this
  have hM2b : ∑ s ∈ range T, ∫ ω, ‖R s (η s ω)‖ ^ 2 ∂μ
      ≤ ∑ s ∈ range T, responseKernel β r (T - 1 - s) ^ 2 * (v / N) := by
    refine sum_le_sum fun s hs => ?_
    calc ∫ ω, ‖R s (η s ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖R s‖ ^ 2 * ‖η s ω‖ ^ 2 ∂μ := by
          refine integral_mono ((hRηL s).integrable_norm_pow (by norm_num))
            (((hηL s).integrable_norm_pow (by norm_num)).const_mul _) fun ω => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((R s).le_opNorm _) 2
      _ = ‖R s‖ ^ 2 * ∫ ω, ‖η s ω‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ responseKernel β r (T - 1 - s) ^ 2 * (v / N) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hRn s hs) 2) (hηv s)
            (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)
  -- assemble
  have hexpand : ∀ ω, ‖ema β (fun t => d t ω) T‖ ^ 2
      = ‖∑ s ∈ range T, R s (ζv s ω)‖ ^ 2
        + 2 * ⟪∑ s ∈ range T, R s (ζv s ω), ∑ s ∈ range T, R s (η s ω)⟫
        + ‖∑ s ∈ range T, R s (η s ω)‖ ^ 2 := fun ω => by rw [hdec, norm_add_sq_real]
  have hI1 : Integrable (fun ω => ‖∑ s ∈ range T, R s (ζv s ω)‖ ^ 2) μ :=
    hZL.integrable_norm_pow (by norm_num)
  have hI2 : Integrable (fun ω => 2 * ⟪∑ s ∈ range T, R s (ζv s ω),
      ∑ s ∈ range T, R s (η s ω)⟫) μ := (integrable_inner_of_memLp hZL hML).const_mul 2
  have hI3 : Integrable (fun ω => ‖∑ s ∈ range T, R s (η s ω)‖ ^ 2) μ :=
    hML.integrable_norm_pow (by norm_num)
  have hI12 : Integrable (fun ω => ‖∑ s ∈ range T, R s (ζv s ω)‖ ^ 2
      + 2 * ⟪∑ s ∈ range T, R s (ζv s ω), ∑ s ∈ range T, R s (η s ω)⟫) μ := hI1.add hI2
  simp_rw [hexpand]
  rw [integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul, hcross, mul_zero, add_zero,
    hM2]
  -- reflect the kernels
  have href1 : ∑ s ∈ range T, responseKernel β r (T - 1 - s) * (ζ / N)
      = ζ / N * ∑ k ∈ range T, responseKernel β r k := by
    rw [← sum_range_reflect (fun k => responseKernel β r k) T, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have href2 : ∑ s ∈ range T, responseKernel β r (T - 1 - s) ^ 2 * (v / N)
      = v / N * ∑ k ∈ range T, responseKernel β r k ^ 2 := by
    rw [← sum_range_reflect (fun k => responseKernel β r k ^ 2) T, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [href1] at hZ2
  rw [href2] at hM2b
  have : (ζ / N * ∑ k ∈ range T, responseKernel β r k) ^ 2
      = ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2 := by ring
  linarith

/-- Square integrability of the paired response `d_t` (from the recursion). -/
lemma memLp_response [IsFiniteMeasure μ] (B : ℕ → W →L[ℝ] W) (d ζv η : ℕ → Ω → W)
    (hd0 : ∀ ω, d 0 ω = 0) (hrec : ∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω)
    (hζL : ∀ t, MemLp (ζv t) 2 μ) (hηL : ∀ t, MemLp (η t) 2 μ) (t : ℕ) : MemLp (d t) 2 μ := by
  induction t with
  | zero =>
    have : d 0 = fun _ => 0 := funext hd0
    rw [this]; exact MemLp.zero'
  | succ t ih =>
    have : d (t + 1) = fun ω => B t (d t ω) + ζv t ω + η t ω := funext (hrec t)
    rw [this]
    exact ((ih.continuousLinearMap_comp (B t)).add (hζL t)).add (hηL t)

end Stochastic

section Generalization

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N : ℕ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **`thm:sample_propagation`, `eq:temporal_generalization_final`.**

Replace-one setting of `thm:potential_stability`. For every replaced index `i` the paired
difference `d_{t,i} = w_t - w_{t,i}` satisfies the hypotheses of `temporal_stability` on the
coupled space with a filtration `𝒢 i` and the same constants `r, ζ, v` (uniformity over replaced
indices); `0 < β < 1`, `0 ≤ r < 1`; `ℓ(·; z)` is `A`-Lipschitz (`A ≥ 0`) on a set containing
every EMA output; integrable risks. Conclusion:
`|γ̃_T| ≤ A [ζ²(1-ρ_T(r))²/(N²(1-r)²) + v(1-β)(1+βr)/(N(1-r²)(1+β)(1-βr))]^{1/2}`. -/
theorem temporal_generalization [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ) (K : Set W)
    (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (𝒢 : Fin N → Filtration ℕ (inferInstance : MeasurableSpace (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)))))
    (B : Fin N → ℕ → W →L[ℝ] W) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : ∀ i t, ‖B i t‖ ≤ r)
    (ζv η : Fin N → ℕ → (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) → W)
    (hd0 : ∀ i ω, traj ω.1 ω.2.1 0 - traj ω.1 (replaced i ω) 0 = 0)
    (hrec : ∀ i t ω, traj ω.1 ω.2.1 (t + 1) - traj ω.1 (replaced i ω) (t + 1)
      = B i t (traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t) + ζv i t ω + η i t ω)
    (hζm : ∀ i t, StronglyMeasurable[𝒢 i 0] (ζv i t)) {ζ v : ℝ} (hζ : 0 ≤ ζ) (hv : 0 ≤ v)
    (hζb : ∀ i t, ∀ᵐ ω ∂(coupled Q P N), ‖ζv i t ω‖ ≤ ζ / N)
    (hηm : ∀ i t, StronglyMeasurable[𝒢 i (t + 1)] (η i t))
    (hηL : ∀ i t, MemLp (η i t) 2 (coupled Q P N))
    (hmart : ∀ i t, (coupled Q P N)[η i t | 𝒢 i t] =ᵐ[coupled Q P N] 0)
    (hηv : ∀ i t, ∫ ω, ‖η i t ω‖ ^ 2 ∂(coupled Q P N) ≤ v / N) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ A * √(ζ ^ 2 * (1 - rhoT β r T) ^ 2 / (N ^ 2 * (1 - r) ^ 2)
          + v * (1 - β) * (1 + β * r) / (N * (1 - r ^ 2) * (1 + β) * (1 - β * r))) := by
  set ν := coupled Q P N
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set d : Fin N → ℕ → (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) → W :=
    fun i t ω => traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t with hddef
  have hζL : ∀ i t, MemLp (ζv i t) 2 ν := fun i t =>
    MemLp.of_bound (((hζm i t).mono ((𝒢 i).le 0)).aestronglyMeasurable) _ (hζb i t)
  have hdL : ∀ i t, MemLp (d i t) 2 ν := fun i =>
    memLp_response (B i) (d i) (ζv i) (η i) (hd0 i) (hrec i) (hζL i) (hηL i)
  have hdeL : ∀ i, MemLp (fun ω => ema β (fun t => d i t ω) T) 2 ν := fun i =>
    memLp_ema_fun β (fun t _ => hdL i t)
  have hgap := abs_gap_le_sum Q P β traj ℓ T K hK hLip hF hFi fun i =>
    ((hdeL i).integrable (by norm_num)).norm.const_mul A
  refine hgap.trans ?_
  -- the per-index second-moment bound
  set bound := ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2
    + v / N * ∑ k ∈ range T, responseKernel β r k ^ 2 with hbound
  have hfinal : bound ≤ ζ ^ 2 * (1 - rhoT β r T) ^ 2 / (N ^ 2 * (1 - r) ^ 2)
      + v * (1 - β) * (1 + β * r) / (N * (1 - r ^ 2) * (1 + β) * (1 - β * r)) := by
    have h1 : ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2
        = ζ ^ 2 * (1 - rhoT β r T) ^ 2 / (N ^ 2 * (1 - r) ^ 2) := by
      rw [response_first_mass hr1.ne]; field_simp
    have h2 := (response_mass_upper hβ0 hβ1 hr0 hr1 T).1
    have h3 : v / N * (chiLim β r / (1 - r ^ 2))
        = v * (1 - β) * (1 + β * r) / (N * (1 - r ^ 2) * (1 + β) * (1 - β * r)) := by
      rw [chiLim]; field_simp
    rw [hbound, h1, ← h3]
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg hv hN.le)
    linarith
  have hper : ∀ i : Fin N, ∫ ω, A * ‖ema β (fun s => d i s ω) T‖ ∂ν ≤ A * √bound := by
    intro i
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_norm_le_sqrt (hdeL i)).trans ?_) hA
    exact Real.sqrt_le_sqrt (temporal_stability (𝒢 i) hβ0.le hβ1.le (B i) (hB i) hr1 (d i) (ζv i)
      (η i) (hd0 i) (hrec i) (hζm i) hζ hv (hζb i) (hηm i) (hηL i) (hmart i) (hηv i) T)
  calc (N : ℝ)⁻¹ * ∑ i, ∫ ω, A * ‖ema β (fun s => traj ω.1 ω.2.1 s
          - traj ω.1 (replaced i ω) s) T‖ ∂ν
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, A * √bound :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hper i) (inv_nonneg.mpr hN.le)
    _ = A * √bound := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfinal) hA

end Generalization

end

end EMA
