/-
Martingale maximal concentration in a real Hilbert space (appendix E, `lem:martingale_moments`,
second display `eq:martingale_maximal_concentration`).

Setting: probability space, filtration `ℱ : Filtration ℕ m₀`, `E` a complete real inner product
space (paper: `ℝ^d` with the Euclidean norm). The finite martingale `(n_j)_{j=0}^T` is encoded
exactly as in `EMA.martingale_isometry`. The bounded-increment hypothesis
`∑_{j=1}^T ‖n_j - n_{j-1}‖_∞² ≤ b²` is stated in `ℝ≥0∞` with `eLpNorm · ∞ μ` (the essential
supremum of the norm), so an infinite essential supremum is never silently truncated.

Proof (the paper cites Pinelis 1994, Thm. 3.5; we give a self-contained proof):
* `Y_j = cosh (λ‖n_{j ∧ T}‖)` is a nonnegative submartingale (subgradient inequality
  `EMA.cosh_norm_ge_tangent` and conditional centering);
* `E cosh (λ‖n_T‖) ≤ ∏_j cosh (λ c_j)` (Pinelis pointwise bound `EMA.cosh_norm_add_le`
  and martingale orthogonality);
* Doob's maximal inequality (`MeasureTheory.maximal_ineq`), `cosh x ≤ exp (x²/2)`,
  `cosh y ≥ e^y / 2`, and `λ = r / b²`.
-/
import EMA.Auxiliary.Martingale
import EMA.Auxiliary.CoshInequalities

namespace EMA

open MeasureTheory Finset Real
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

noncomputable section

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An essential-supremum bound gives an a.e. pointwise bound. -/
lemma ae_norm_le_of_eLpNorm_top_le {f : Ω → E} {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm f ∞ μ ≤ ENNReal.ofReal c) : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ c := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with ω hω
  have h' := hω.trans (eLpNormEssSup_le_eLpNorm_top.trans h)
  rw [← ofReal_norm] at h'
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h'

lemma norm_coshGrad (lam : ℝ) (x : E) : ‖coshGrad lam x‖ = |lam| * |sinh (lam * ‖x‖)| := by
  by_cases h0 : x = 0
  · simp [coshGrad, h0]
  have ha : 0 < ‖x‖ := norm_pos_iff.2 h0
  rw [coshGrad, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ha]
  field_simp

lemma norm_pinVec (lam c : ℝ) (x : E) :
    ‖pinVec lam c x‖ = |sinh (lam * ‖x‖)| * |sinh (lam * c)| / |c| := by
  by_cases h0 : x = 0
  · simp [pinVec, h0]
  have ha : 0 < ‖x‖ := norm_pos_iff.2 h0
  rw [pinVec, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos ha]
  by_cases hc : c = 0
  · simp [hc]
  field_simp

lemma abs_sinh_le_of_le {y B : ℝ} (hy : 0 ≤ y) (hyB : y ≤ B) : |sinh y| ≤ sinh B := by
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 hy)]
  exact Real.sinh_le_sinh.2 hyB

lemma stronglyMeasurable_coshGrad {m : MeasurableSpace Ω} {f : Ω → E}
    (hf : StronglyMeasurable[m] f) (lam : ℝ) :
    StronglyMeasurable[m] (fun ω => coshGrad lam (f ω)) := by
  have hm : Measurable[m] (fun ω => ‖f ω‖) := hf.norm.measurable
  have hk : StronglyMeasurable[m] (fun ω => lam * sinh (lam * ‖f ω‖) / ‖f ω‖) :=
    ((measurable_const.mul (Real.continuous_sinh.measurable.comp (measurable_const.mul hm))).div
      hm).stronglyMeasurable
  exact hk.smul hf

lemma stronglyMeasurable_pinVec {m : MeasurableSpace Ω} {f : Ω → E}
    (hf : StronglyMeasurable[m] f) (lam c : ℝ) :
    StronglyMeasurable[m] (fun ω => pinVec lam c (f ω)) := by
  have hm : Measurable[m] (fun ω => ‖f ω‖) := hf.norm.measurable
  have hk : StronglyMeasurable[m]
      (fun ω => sinh (lam * ‖f ω‖) * sinh (lam * c) / (c * ‖f ω‖)) :=
    (((Real.continuous_sinh.measurable.comp (measurable_const.mul hm)).mul measurable_const).div
      (measurable_const.mul hm)).stronglyMeasurable
  exact hk.smul hf

/-- `eq:martingale_maximal_concentration`: Hilbert-space maximal concentration for a martingale
`(n_j)_{j=0}^T` with `n_0 = 0`, `E‖n_T‖² < ∞`, and `∑_{j=1}^T ‖n_j - n_{j-1}‖_∞² ≤ b²`:
`P(max_{0 ≤ j ≤ T} ‖n_j‖ ≥ r) ≤ 2 exp(-r²/(2b²))` for every `r ≥ 0`. -/
theorem martingale_maximal_concentration [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n : ℕ → Ω → E} {T : ℕ}
    (hadapt : ∀ j ≤ T, StronglyMeasurable[ℱ j] (n j))
    (hmart : ∀ i j, i ≤ j → j ≤ T → μ[n j | ℱ i] =ᵐ[μ] n i) (h0 : n 0 =ᵐ[μ] 0)
    (hT : MemLp (n T) 2 μ) {b : ℝ} (hb : 0 < b)
    (hinc : ∑ j ∈ Icc 1 T, eLpNorm (fun ω => n j ω - n (j - 1) ω) ∞ μ ^ 2
      ≤ ENNReal.ofReal (b ^ 2))
    {r : ℝ} (hr : 0 ≤ r) :
    μ {ω | r ≤ (range (T + 1)).sup' nonempty_range_add_one (fun j => ‖n j ω‖)}
      ≤ ENNReal.ofReal (2 * exp (-(r ^ 2 / (2 * b ^ 2)))) := by
  have hL : ∀ j ≤ T, MemLp (n j) 2 μ := fun j hj => martingale_memLp ℱ hmart hT hj
  -- deterministic increment bounds `c_j`
  set e : ℕ → ℝ≥0∞ := fun j => eLpNorm (fun ω => n j ω - n (j - 1) ω) ∞ μ with he
  set c : ℕ → ℝ := fun j => (e j).toReal with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => ENNReal.toReal_nonneg
  have hsq_fin : ∀ j ∈ Icc 1 T, e j ^ 2 ≠ ∞ := by
    intro j hj
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((single_le_sum (f := fun j => e j ^ 2)
      (fun _ _ => zero_le) hj).trans hinc)
  have he_fin : ∀ j ∈ Icc 1 T, e j ≠ ∞ := by
    intro j hj htop
    exact hsq_fin j hj (by rw [htop]; exact ENNReal.top_pow two_ne_zero)
  have hinc_ae : ∀ j ∈ Icc 1 T, ∀ᵐ ω ∂μ, ‖n j ω - n (j - 1) ω‖ ≤ c j := by
    intro j hj
    exact ae_norm_le_of_eLpNorm_top_le (hc0 j) (le_of_eq (ENNReal.ofReal_toReal (he_fin j hj)).symm)
  have hsumc : ∑ j ∈ Icc 1 T, c j ^ 2 ≤ b ^ 2 := by
    have : ∑ j ∈ Icc 1 T, c j ^ 2 = (∑ j ∈ Icc 1 T, e j ^ 2).toReal := by
      rw [ENNReal.toReal_sum hsq_fin]
      simp [hc, ENNReal.toReal_pow]
    rw [this]
    calc (∑ j ∈ Icc 1 T, e j ^ 2).toReal ≤ (ENNReal.ofReal (b ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hinc
      _ = b ^ 2 := ENNReal.toReal_ofReal (sq_nonneg b)
  -- a.e. boundedness of the martingale
  set B := ∑ j ∈ Icc 1 T, c j with hB
  have hbd' : ∀ j, j ≤ T → ∀ᵐ ω ∂μ, ‖n j ω‖ ≤ ∑ i ∈ Icc 1 j, c i := by
    intro j
    induction j with
    | zero =>
      intro _
      filter_upwards [h0] with ω hω
      simp [hω]
    | succ j ih =>
      intro hj
      have hmem : j + 1 ∈ Icc 1 T := mem_Icc.2 ⟨by omega, hj⟩
      filter_upwards [ih (by omega), hinc_ae (j + 1) hmem] with ω h1 h2
      simp only [Nat.add_sub_cancel] at h2
      rw [sum_Icc_succ_top (by omega)]
      calc ‖n (j + 1) ω‖ ≤ ‖n j ω‖ + ‖n (j + 1) ω - n j ω‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ _ := add_le_add h1 h2
  have hbd : ∀ j, j ≤ T → ∀ᵐ ω ∂μ, ‖n j ω‖ ≤ B := by
    intro j hj
    filter_upwards [hbd' j hj] with ω hω
    exact hω.trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hj)
      (fun i _ _ => hc0 i))
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => hc0 i
  -- the parameter `λ = r / b²`
  set lam := r / b ^ 2 with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hr (sq_nonneg b)
  -- integrability of `cosh (λ‖n_j‖)`
  have hcosh_meas : ∀ j ≤ T, StronglyMeasurable[ℱ j] (fun ω => cosh (lam * ‖n j ω‖)) :=
    fun j hj => Real.continuous_cosh.comp_stronglyMeasurable ((hadapt j hj).norm.const_mul lam)
  have hcosh_bd : ∀ j ≤ T, ∀ᵐ ω ∂μ, ‖cosh (lam * ‖n j ω‖)‖ ≤ cosh (lam * B) := by
    intro j hj
    filter_upwards [hbd j hj] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg hlam0 (norm_nonneg _)), abs_of_nonneg (mul_nonneg hlam0 hB0)]
    exact mul_le_mul_of_nonneg_left hω hlam0
  have hcosh_int : ∀ j ≤ T, Integrable (fun ω => cosh (lam * ‖n j ω‖)) μ := fun j hj =>
    Integrable.of_bound ((hcosh_meas j hj).mono (ℱ.le j)).aestronglyMeasurable _ (hcosh_bd j hj)
  -- the stopped process `Y_k = cosh (λ‖n_{k ∧ T}‖)`
  set Y : ℕ → Ω → ℝ := fun k ω => cosh (lam * ‖n (min k T) ω‖) with hY
  have hY_meas : StronglyAdapted ℱ Y := fun k =>
    (hcosh_meas (min k T) (min_le_right _ _)).mono (ℱ.mono (min_le_left _ _))
  have hY_int : ∀ k, Integrable (Y k) μ := fun k => hcosh_int (min k T) (min_le_right _ _)
  have hY_step : ∀ k, Y k ≤ᵐ[μ] μ[Y (k + 1) | ℱ k] := by
    intro k
    by_cases hk : T ≤ k
    · have hYk : Y (k + 1) = Y k := by
        simp only [hY, min_eq_right hk, min_eq_right (hk.trans (Nat.le_succ k))]
      rw [hYk, condExp_of_stronglyMeasurable (ℱ.le k) (hY_meas k) (hY_int k)]
    · rw [not_le] at hk
      have hk1 : k + 1 ≤ T := hk
      have hYk : Y k = fun ω => cosh (lam * ‖n k ω‖) := by
        simp only [hY, min_eq_left hk.le]
      have hYk1 : Y (k + 1) = fun ω => cosh (lam * ‖n (k + 1) ω‖) := by
        simp only [hY, min_eq_left hk1]
      set Z : Ω → E := fun ω => coshGrad lam (n k ω) with hZ
      have hZm : StronglyMeasurable[ℱ k] Z := stronglyMeasurable_coshGrad (hadapt k hk.le) lam
      have hZL : MemLp Z 2 μ := by
        refine MemLp.of_bound (hZm.mono (ℱ.le k)).aestronglyMeasurable (|lam| * sinh (lam * B)) ?_
        filter_upwards [hbd k hk.le] with ω hω
        rw [hZ, norm_coshGrad]
        exact mul_le_mul_of_nonneg_left (abs_sinh_le_of_le (mul_nonneg hlam0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hω hlam0)) (abs_nonneg _)
      have hD : MemLp (fun ω => n (k + 1) ω - n k ω) 2 μ := (hL (k + 1) hk1).sub (hL k hk.le)
      have hI : Integrable (fun ω => ⟪Z ω, n (k + 1) ω - n k ω⟫) μ := integrable_inner_of_memLp hZL hD
      have hlow_int : Integrable (fun ω => cosh (lam * ‖n k ω‖) + ⟪Z ω, n (k + 1) ω - n k ω⟫) μ :=
        (hcosh_int k hk.le).add hI
      have hmono := condExp_mono (m := ℱ k) hlow_int (hcosh_int (k + 1) hk1)
        (Filter.Eventually.of_forall fun ω => by
          have := cosh_norm_ge_tangent lam (n k ω) (n (k + 1) ω)
          simpa [hZ] using this)
      have hadd := condExp_add (m := ℱ k) (hcosh_int k hk.le) hI
      have hfirst : μ[fun ω => cosh (lam * ‖n k ω‖) | ℱ k] = fun ω => cosh (lam * ‖n k ω‖) :=
        condExp_of_stronglyMeasurable (ℱ.le k) (hcosh_meas k hk.le) (hcosh_int k hk.le)
      have hcent : μ[fun ω => ⟪Z ω, n (k + 1) ω - n k ω⟫ | ℱ k] =ᵐ[μ] 0 := by
        have hc' : (fun ω => ⟪Z ω, n (k + 1) ω - n k ω⟫) =ᵐ[μ]
            fun ω => ⟪Z ω, n (k + 1) ω - μ[n (k + 1) | ℱ k] ω⟫ := by
          filter_upwards [hmart k (k + 1) (by omega) hk1] with ω hω
          rw [hω]
        exact (condExp_congr_ae hc').trans
          (condExp_inner_centered (ℱ.le k) hZL hZm.aestronglyMeasurable (hL (k + 1) hk1))
      rw [hYk, hYk1]
      filter_upwards [hmono, hadd, hcent] with ω h1 h2 h3
      have h2' : μ[fun ω => cosh (lam * ‖n k ω‖) + ⟪Z ω, n (k + 1) ω - n k ω⟫ | ℱ k] ω =
          cosh (lam * ‖n k ω‖) := by
        have := h2
        simp only [Pi.add_apply] at this
        rw [show (fun ω => cosh (lam * ‖n k ω‖) + ⟪Z ω, n (k + 1) ω - n k ω⟫) =
          (fun ω => cosh (lam * ‖n k ω‖)) + fun ω => ⟪Z ω, n (k + 1) ω - n k ω⟫ from rfl, this,
          hfirst, h3]
        simp
      rw [← h2']
      exact h1
  have hsub : Submartingale Y ℱ μ := submartingale_nat hY_meas hY_int hY_step
  have hnonneg : 0 ≤ Y := fun k ω => (Real.cosh_pos _).le
  -- the exponential moment bound
  have hprod : ∀ k ≤ T, ∫ ω, cosh (lam * ‖n k ω‖) ∂μ ≤ ∏ j ∈ Icc 1 k, cosh (lam * c j) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (fun ω => cosh (lam * ‖n 0 ω‖)) =ᵐ[μ] fun _ => (1 : ℝ) := by
        filter_upwards [h0] with ω hω
        simp [hω]
      rw [integral_congr_ae this]
      simp
    | succ k ih =>
      intro hk1
      have hk : k ≤ T := by omega
      have hmem : k + 1 ∈ Icc 1 T := mem_Icc.2 ⟨by omega, hk1⟩
      set P : Ω → E := fun ω => pinVec lam (c (k + 1)) (n k ω) with hP
      have hPm : StronglyMeasurable[ℱ k] P := stronglyMeasurable_pinVec (hadapt k hk) _ _
      have hPL : MemLp P 2 μ := by
        refine MemLp.of_bound (hPm.mono (ℱ.le k)).aestronglyMeasurable
          (sinh (lam * B) * |sinh (lam * c (k + 1))| / |c (k + 1)|) ?_
        filter_upwards [hbd k hk] with ω hω
        rw [hP, norm_pinVec]
        gcongr
        exact abs_sinh_le_of_le (mul_nonneg hlam0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hω hlam0)
      have hD : MemLp (fun ω => n (k + 1) ω - n k ω) 2 μ := (hL (k + 1) hk1).sub (hL k hk)
      have hI : Integrable (fun ω => ⟪P ω, n (k + 1) ω - n k ω⟫) μ :=
        integrable_inner_of_memLp hPL hD
      have hzero : ∫ ω, ⟪P ω, n (k + 1) ω - n k ω⟫ ∂μ = 0 := by
        have hc' : (fun ω => ⟪P ω, n (k + 1) ω - n k ω⟫) =ᵐ[μ]
            fun ω => ⟪P ω, n (k + 1) ω - μ[n (k + 1) | ℱ k] ω⟫ := by
          filter_upwards [hmart k (k + 1) (by omega) hk1] with ω hω
          rw [hω]
        rw [integral_congr_ae hc']
        exact integral_inner_centered (ℱ.le k) hPL hPm.aestronglyMeasurable (hL (k + 1) hk1)
      have hpt : (fun ω => cosh (lam * ‖n (k + 1) ω‖)) ≤ᵐ[μ]
          fun ω => cosh (lam * ‖n k ω‖) * cosh (lam * c (k + 1)) + ⟪P ω, n (k + 1) ω - n k ω⟫ := by
        filter_upwards [hinc_ae (k + 1) hmem] with ω hω
        simp only [Nat.add_sub_cancel] at hω
        have := cosh_norm_add_le hlam0 (hc0 (k + 1)) (n k ω) (n (k + 1) ω - n k ω) hω
        rwa [add_sub_cancel] at this
      have hle : ∫ ω, cosh (lam * ‖n (k + 1) ω‖) ∂μ ≤ ∫ ω, (cosh (lam * ‖n k ω‖) *
          cosh (lam * c (k + 1)) + ⟪P ω, n (k + 1) ω - n k ω⟫) ∂μ :=
        integral_mono_ae (hcosh_int (k + 1) hk1) (((hcosh_int k hk).mul_const _).add hI) hpt
      rw [integral_add ((hcosh_int k hk).mul_const _) hI, hzero, add_zero, integral_mul_const]
        at hle
      rw [prod_Icc_succ_top (by omega)]
      calc ∫ ω, cosh (lam * ‖n (k + 1) ω‖) ∂μ
          ≤ (∫ ω, cosh (lam * ‖n k ω‖) ∂μ) * cosh (lam * c (k + 1)) := hle
        _ ≤ (∏ j ∈ Icc 1 k, cosh (lam * c j)) * cosh (lam * c (k + 1)) :=
          mul_le_mul_of_nonneg_right (ih hk) (Real.cosh_pos _).le
  set M := exp (lam ^ 2 * b ^ 2 / 2) with hM
  have hprodM : ∏ j ∈ Icc 1 T, cosh (lam * c j) ≤ M := by
    calc ∏ j ∈ Icc 1 T, cosh (lam * c j) ≤ ∏ j ∈ Icc 1 T, exp ((lam * c j) ^ 2 / 2) :=
          prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le) (fun j _ => Real.cosh_le_exp_half_sq _)
      _ = exp (lam ^ 2 / 2 * ∑ j ∈ Icc 1 T, c j ^ 2) := by
          rw [← Real.exp_sum, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => by ring
      _ ≤ M := by
          rw [hM]
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_left hsumc (by positivity : (0 : ℝ) ≤ lam ^ 2 / 2)
          linarith
  -- Doob's maximal inequality
  set ε : ℝ≥0 := Real.toNNReal (cosh (lam * r)) with hε
  have hεr : (ε : ℝ) = cosh (lam * r) := Real.coe_toNNReal _ (Real.cosh_pos _).le
  have hdoob := maximal_ineq hsub hnonneg (ε := ε) T
  set S := {ω | (ε : ℝ) ≤ (range (T + 1)).sup' nonempty_range_add_one fun k => Y k ω} with hS
  have hsubset : {ω | r ≤ (range (T + 1)).sup' nonempty_range_add_one (fun j => ‖n j ω‖)} ⊆ S := by
    intro ω hω
    have hω' : r ≤ (range (T + 1)).sup' nonempty_range_add_one (fun j => ‖n j ω‖) := hω
    obtain ⟨j, hj, hle⟩ := (le_sup'_iff _).1 hω'
    show (ε : ℝ) ≤ _
    rw [le_sup'_iff]
    refine ⟨j, hj, ?_⟩
    rw [mem_range] at hj
    rw [hεr, hY]
    simp only [min_eq_left (Nat.lt_succ_iff.1 hj)]
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam0 hr),
      abs_of_nonneg (mul_nonneg hlam0 (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hle hlam0
  have hint_le : ∫ ω in S, Y T ω ∂μ ≤ M := by
    have h1 : ∫ ω in S, Y T ω ∂μ ≤ ∫ ω, Y T ω ∂μ :=
      setIntegral_le_integral (hY_int T) (Filter.Eventually.of_forall fun ω => hnonneg T ω)
    have h2 : ∫ ω, Y T ω ∂μ = ∫ ω, cosh (lam * ‖n T ω‖) ∂μ := by simp [hY]
    linarith [hprod T le_rfl]
  have hcosh_pos : 0 < cosh (lam * r) := Real.cosh_pos _
  have hεS : (ε : ℝ≥0∞) * μ S ≤ ENNReal.ofReal M :=
    hdoob.trans (ENNReal.ofReal_le_ofReal hint_le)
  have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal (cosh (lam * r)) := rfl
  have hμS : μ S ≤ ENNReal.ofReal (M / cosh (lam * r)) := by
    rw [ENNReal.ofReal_div_of_pos hcosh_pos, ENNReal.le_div_iff_mul_le
      (Or.inl (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hcosh_pos))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← hε_eq]
    exact hεS
  refine (measure_mono hsubset).trans (hμS.trans (ENNReal.ofReal_le_ofReal ?_))
  -- real inequality: `M / cosh (λ r) ≤ 2 exp (-(r²/(2b²)))`
  rw [div_le_iff₀ hcosh_pos]
  have hcosh_ge : exp (lam * r) / 2 ≤ cosh (lam * r) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(lam * r))
    linarith
  have hexp : exp (-(r ^ 2 / (2 * b ^ 2))) * exp (lam * r) = M := by
    rw [← Real.exp_add, hM, hlam]
    congr 1
    field_simp
    ring
  have hpos : 0 ≤ 2 * exp (-(r ^ 2 / (2 * b ^ 2))) := by positivity
  calc M = 2 * exp (-(r ^ 2 / (2 * b ^ 2))) * (exp (lam * r) / 2) := by rw [← hexp]; ring
    _ ≤ 2 * exp (-(r ^ 2 / (2 * b ^ 2))) * cosh (lam * r) :=
        mul_le_mul_of_nonneg_left hcosh_ge hpos

/-- `lem:martingale_moments`: both displays, under the lemma's standing hypotheses. -/
theorem martingale_moments [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n : ℕ → Ω → E} {T : ℕ}
    (hadapt : ∀ j ≤ T, StronglyMeasurable[ℱ j] (n j))
    (hmart : ∀ i j, i ≤ j → j ≤ T → μ[n j | ℱ i] =ᵐ[μ] n i) (h0 : n 0 =ᵐ[μ] 0)
    (hT : MemLp (n T) 2 μ) :
    ∫ ω, ‖n T ω‖ ^ 2 ∂μ = ∑ j ∈ range T, ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ ∧
    ∀ b : ℝ, 0 < b →
      ∑ j ∈ Icc 1 T, eLpNorm (fun ω => n j ω - n (j - 1) ω) ∞ μ ^ 2 ≤ ENNReal.ofReal (b ^ 2) →
      ∀ r : ℝ, 0 ≤ r →
        μ {ω | r ≤ (range (T + 1)).sup' nonempty_range_add_one (fun j => ‖n j ω‖)}
          ≤ ENNReal.ofReal (2 * exp (-(r ^ 2 / (2 * b ^ 2)))) :=
  ⟨martingale_isometry ℱ hadapt hmart h0 hT, fun _ hb hinc _ hr =>
    martingale_maximal_concentration ℱ hadapt hmart h0 hT hb hinc hr⟩

end

end EMA
