/-
Conditional moments of minibatch gradients (appendix E, `lem:minibatch_moments`), at a fixed
step `t`. `m ≤ m₀` is `𝓕_t`; `gs i` (`i < b`) are the sample gradients `g_{t,i}`; `grad` is
`∇𝓛(w_t)` (an `𝓕_t`-measurable random vector); `g_t = b⁻¹ ∑_i g_{t,i}` and `ξ_t = g_t - grad`.

* `minibatch_unbiased` : `E[ξ_t | 𝓕_t] = 0` a.e., from `E[g_{t,i} | 𝓕_t] = ∇𝓛(w_t)`.
* `minibatch_variance_of_orthogonal` : `E[‖ξ_t‖² | 𝓕_t] ≤ σ²/b` a.e. (`eq:minibatch_variance`)
  under ass:sample_gradient_variance and the vanishing of the conditional cross-covariances
  `E[⟪g_{t,i} - ∇𝓛, g_{t,j} - ∇𝓛⟫ | 𝓕_t] = 0` (`i ≠ j`).

* `minibatch_moments` : conditional mean and variance under `iCondIndepFun`.
* `minibatch_moments_condLaw` : the corresponding bounds using pairwise products of regular
  conditional laws on an arbitrary probability space.
* `minibatch_bounded_ae` : almost-sure bounds on the minibatch and conditional mean.
-/
import EMA.Auxiliary.CondIndepProduct
import EMA.Auxiliary.CondLaw

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Minibatch mean `g_t = b⁻¹ ∑_{i<b} g_{t,i}`. -/
def minibatch {b : ℕ} (gs : Fin b → Ω → E) (ω : Ω) : E := (b : ℝ)⁻¹ • ∑ i, gs i ω

omit [CompleteSpace E] in
lemma minibatch_sub {b : ℕ} (hb : 1 ≤ b) (gs : Fin b → Ω → E) (grad : Ω → E) (ω : Ω) :
    minibatch gs ω - grad ω = (b : ℝ)⁻¹ • ∑ i, (gs i ω - grad ω) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [minibatch, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb', one_smul]

/-- `E[ξ_t | 𝓕_t] = 0` a.e. under `E[g_{t,i} | 𝓕_t] = ∇𝓛(w_t)` (`b ≥ 1`). -/
theorem minibatch_unbiased [IsFiniteMeasure μ] (hm : m ≤ m₀) {b : ℕ} (hb : 1 ≤ b)
    {gs : Fin b → Ω → E} (hgs : ∀ i, Integrable (gs i) μ) {grad : Ω → E}
    (hgrad : StronglyMeasurable[m] grad) (hgradi : Integrable grad μ)
    (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    μ[fun ω => minibatch gs ω - grad ω | m] =ᵐ[μ] 0 := by
  have hD : ∀ i, Integrable (fun ω => gs i ω - grad ω) μ := fun i => (hgs i).sub hgradi
  have hfun : (fun ω => minibatch gs ω - grad ω)
      = (b : ℝ)⁻¹ • ∑ i, (fun ω => gs i ω - grad ω) := by
    funext ω
    rw [minibatch_sub hb, Pi.smul_apply, Finset.sum_apply]
  rw [hfun]
  have h1 := condExp_smul (m := m) (μ := μ) (b : ℝ)⁻¹ (∑ i, (fun ω => gs i ω - grad ω))
  have h2 := condExp_finsetSum (m := m) (μ := μ) (s := Finset.univ)
    (f := fun i ω => gs i ω - grad ω) (fun i _ => hD i)
  have h3 : ∀ i, μ[fun ω => gs i ω - grad ω | m] =ᵐ[μ] 0 := by
    intro i
    have hs := condExp_sub (m := m) (hgs i) hgradi
    have hg : μ[grad | m] = grad := condExp_of_stronglyMeasurable hm hgrad hgradi
    filter_upwards [hs, hmean i] with ω hω hω'
    have : (fun ω => gs i ω - grad ω) = gs i - grad := rfl
    rw [this, hω, Pi.sub_apply, hω', hg]
    simp
  have h4 : ∀ᵐ ω ∂μ, ∀ i, μ[fun ω => gs i ω - grad ω | m] ω = 0 :=
    ae_all_iff.2 fun i => (h3 i).mono fun ω h => by simpa using h
  filter_upwards [h1, h2, h4] with ω e1 e2 e4
  rw [e1, Pi.smul_apply, e2, Finset.sum_apply]
  simp [e4]

omit [CompleteSpace E] in
/-- `eq:minibatch_variance` under vanishing conditional cross-covariances:
if `E[‖g_{t,i} - ∇𝓛‖² | 𝓕_t] ≤ σ²` and
`E[⟪g_{t,i} - ∇𝓛, g_{t,j} - ∇𝓛⟫ | 𝓕_t] = 0` for `i ≠ j`, then `E[‖ξ_t‖² | 𝓕_t] ≤ σ²/b` a.e. -/
theorem minibatch_variance_of_orthogonal [IsFiniteMeasure μ] {b : ℕ} (hb : 1 ≤ b)
    {gs : Fin b → Ω → E} (hgs : ∀ i, MemLp (gs i) 2 μ) {grad : Ω → E} (hgradi : MemLp grad 2 μ)
    {σ : ℝ}
    (hvar : ∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2)
    (horth : ∀ i j, i ≠ j →
      μ[fun ω => ⟪gs i ω - grad ω, gs j ω - grad ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2 / b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  set D : Fin b → Ω → E := fun i ω => gs i ω - grad ω with hDdef
  have hDL : ∀ i, MemLp (D i) 2 μ := fun i => (hgs i).sub hgradi
  set F : Fin b × Fin b → Ω → ℝ := fun p ω => ((b : ℝ)⁻¹ ^ 2) * ⟪D p.1 ω, D p.2 ω⟫ with hFdef
  have hFi : ∀ p, Integrable (F p) μ := fun p =>
    (integrable_inner_of_memLp (hDL p.1) (hDL p.2)).const_mul _
  have hfun : (fun ω => ‖minibatch gs ω - grad ω‖ ^ 2) = ∑ p : Fin b × Fin b, F p := by
    funext ω
    rw [minibatch_sub hb, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq (∑ i, (gs i ω - grad ω)), sum_inner,
      Finset.sum_apply, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
  rw [hfun]
  have h1 := condExp_finsetSum (m := m) (μ := μ) (s := Finset.univ) (f := F)
    (fun p _ => hFi p)
  have h2 : ∀ p : Fin b × Fin b, μ[F p | m] =ᵐ[μ]
      fun ω => ((b : ℝ)⁻¹ ^ 2) * μ[fun ω => ⟪D p.1 ω, D p.2 ω⟫ | m] ω := by
    intro p
    have := condExp_smul (m := m) (μ := μ) ((b : ℝ)⁻¹ ^ 2) (fun ω => ⟪D p.1 ω, D p.2 ω⟫)
    filter_upwards [this] with ω hω
    have hF : F p = ((b : ℝ)⁻¹ ^ 2) • (fun ω => ⟪D p.1 ω, D p.2 ω⟫) := by
      funext ω; simp [hFdef, smul_eq_mul]
    rw [hF, hω, Pi.smul_apply, smul_eq_mul]
  have h2' : ∀ᵐ ω ∂μ, ∀ p : Fin b × Fin b, μ[F p | m] ω
      = ((b : ℝ)⁻¹ ^ 2) * μ[fun ω => ⟪D p.1 ω, D p.2 ω⟫ | m] ω :=
    ae_all_iff.2 fun p => (h2 p)
  have hv : ∀ᵐ ω ∂μ, ∀ i, μ[fun ω => ‖D i ω‖ ^ 2 | m] ω ≤ σ ^ 2 :=
    ae_all_iff.2 fun i => hvar i
  have ho : ∀ᵐ ω ∂μ, ∀ p : Fin b × Fin b, p.1 ≠ p.2 →
      μ[fun ω => ⟪D p.1 ω, D p.2 ω⟫ | m] ω = 0 := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun ω h => absurd hp h
    · filter_upwards [horth p.1 p.2 hp] with ω hω _
      simpa using hω
  filter_upwards [h1, h2', hv, ho] with ω e1 e2 ev eo
  rw [e1, Finset.sum_apply]
  simp_rw [e2]
  calc ∑ p : Fin b × Fin b, (b : ℝ)⁻¹ ^ 2 * μ[fun ω => ⟪D p.1 ω, D p.2 ω⟫ | m] ω
      ≤ ∑ p : Fin b × Fin b, (if p.1 = p.2 then (b : ℝ)⁻¹ ^ 2 * σ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs with hp
        · have hd : (fun ω => ⟪D p.1 ω, D p.2 ω⟫) = fun ω => ‖D p.1 ω‖ ^ 2 := by
            funext ω; rw [← hp, real_inner_self_eq_norm_sq]
          rw [hd]
          exact mul_le_mul_of_nonneg_left (ev p.1) (by positivity)
        · rw [eo p hp, mul_zero]
    _ = σ ^ 2 / b := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Pull-out property for the inner product: `E[⟪Z, x⟫ | m] = ⟪Z, E[x | m]⟫` for `m`-measurable
`Z ∈ L²` and `x ∈ L²`. -/
lemma condExp_inner_left_of_measurable [IsFiniteMeasure μ] {Z x : Ω → E} (hZ : MemLp Z 2 μ)
    (hZm : AEStronglyMeasurable[m] Z μ) (hx : MemLp x 2 μ) :
    μ[fun ω => ⟪Z ω, x ω⟫ | m] =ᵐ[μ] fun ω => ⟪Z ω, μ[x | m] ω⟫ :=
  condExp_bilin_of_aestronglyMeasurable_left (m := m) (μ := μ) (innerSL ℝ (E := E)) hZm
    (integrable_inner_of_memLp hZ hx) (hx.integrable one_le_two)

/-- `eq:minibatch_covariance_independent`, trace form: for two conditionally independent
(given `𝓕_t`) sample gradients with conditional mean `∇𝓛(w_t)`, the conditional
cross-covariance vanishes, `E[⟪g_{t,i} - ∇𝓛, g_{t,j} - ∇𝓛⟫ | 𝓕_t] = 0` a.e. -/
theorem condExp_inner_centered_of_condIndep [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hm : m ≤ m₀) {X Y grad : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (hXL : MemLp X 2 μ) (hYL : MemLp Y 2 μ) (hind : ProbabilityTheory.CondIndepFun m hm X Y μ)
    (hgrad : StronglyMeasurable[m] grad) (hXm : μ[X | m] =ᵐ[μ] grad)
    (hYm : μ[Y | m] =ᵐ[μ] grad) :
    μ[fun ω => ⟪X ω - grad ω, Y ω - grad ω⟫ | m] =ᵐ[μ] 0 := by
  have hgL : MemLp grad 2 μ := (hXL.condExp (m := m) (by norm_num)).ae_eq hXm
  have hgm : AEStronglyMeasurable[m] grad μ := hgrad.aestronglyMeasurable
  have iXY := integrable_inner_of_memLp hXL hYL
  have igX := integrable_inner_of_memLp hgL hXL
  have igY := integrable_inner_of_memLp hgL hYL
  have igg := integrable_inner_of_memLp hgL hgL
  have hpt : (fun ω => ⟪X ω - grad ω, Y ω - grad ω⟫) =
      ((fun ω => ⟪X ω, Y ω⟫) - ((fun ω => ⟪grad ω, X ω⟫) + fun ω => ⟪grad ω, Y ω⟫))
        + fun ω => ⟪grad ω, grad ω⟫ := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, inner_sub_left, inner_sub_right,
      real_inner_comm (grad ω) (X ω)]
    ring
  rw [hpt]
  have e1 := condExp_add (m := m) (iXY.sub (igX.add igY)) igg
  have e2 := condExp_sub (m := m) iXY (igX.add igY)
  have e3 := condExp_add (m := m) igX igY
  have pXY := condExp_inner_of_condIndepFun hm hX hY hXL hYL hind
  have pgX := condExp_inner_left_of_measurable hgL hgm hXL
  have pgY := condExp_inner_left_of_measurable hgL hgm hYL
  have hgg : StronglyMeasurable[m] (fun ω => ⟪grad ω, grad ω⟫) := hgrad.inner hgrad
  have pgg : μ[fun ω => ⟪grad ω, grad ω⟫ | m] = fun ω => ⟪grad ω, grad ω⟫ :=
    condExp_of_stronglyMeasurable hm hgg igg
  filter_upwards [e1, e2, e3, pXY, pgX, pgY, hXm, hYm] with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, h5, h6, pgg, h7, h8]
  simp

/-- `lem:minibatch_moments`. Fixed step `t`: `m = 𝓕_t ≤ m₀`, sample gradients
`g_{t,i}` (`i < b`, `b ≥ 1`) that are measurable, square integrable, mutually conditionally
independent given `𝓕_t` (Mathlib's `iCondIndepFun`, which requires a standard Borel `Ω`), with
`E[g_{t,i} | 𝓕_t] = ∇𝓛(w_t)` for an `𝓕_t`-measurable `∇𝓛(w_t)`. Then
(i) `E[ξ_t | 𝓕_t] = 0` a.e. for `ξ_t = b⁻¹∑_i g_{t,i} - ∇𝓛(w_t)`, and
(ii) under ass:sample_gradient_variance, `E[‖ξ_t‖² | 𝓕_t] ≤ σ²/b` a.e. (`eq:minibatch_variance`).
The sample gradients may have different conditional distributions. -/
theorem minibatch_moments [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hm : m ≤ m₀) {b : ℕ} (hb : 1 ≤ b) {gs : Fin b → Ω → E} (hmeas : ∀ i, Measurable (gs i))
    (hL2 : ∀ i, MemLp (gs i) 2 μ) (hind : ProbabilityTheory.iCondIndepFun m hm gs μ)
    {grad : Ω → E} (hgrad : StronglyMeasurable[m] grad) (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    μ[fun ω => minibatch gs ω - grad ω | m] =ᵐ[μ] 0 ∧
    ∀ σ : ℝ, (∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2) →
      μ[fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2 / b := by
  have i0 : Fin b := ⟨0, hb⟩
  have hgL : MemLp grad 2 μ := ((hL2 i0).condExp (m := m) (by norm_num)).ae_eq (hmean i0)
  refine ⟨minibatch_unbiased hm hb (fun i => (hL2 i).integrable one_le_two) hgrad
    (hgL.integrable one_le_two) hmean, fun σ hvar => ?_⟩
  exact minibatch_variance_of_orthogonal hb hL2 hgL hvar fun i j hij =>
    condExp_inner_centered_of_condIndep hm (hmeas i) (hmeas j) (hL2 i) (hL2 j)
      (hind.condIndepFun hij) hgrad (hmean i) (hmean j)

/-- Last sentence of the proof of `lem:minibatch_moments`: under ass:bounded_sample_gradients
(`‖g_{t,i}‖ ≤ G`), the triangle inequality gives `‖g_t‖ ≤ b⁻¹ ∑_i ‖g_{t,i}‖ ≤ G`, and conditional
Jensen gives `‖∇𝓛(w_t)‖ = ‖E[g_{t,1} | 𝓕_t]‖ ≤ G` a.e. -/
theorem minibatch_bounded [IsFiniteMeasure μ] {b : ℕ} (hb : 1 ≤ b) {gs : Fin b → Ω → E}
    {G : ℝ} (hG0 : 0 ≤ G) (hbd : ∀ i ω, ‖gs i ω‖ ≤ G) {grad : Ω → E}
    (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    (∀ ω, ‖minibatch gs ω‖ ≤ G) ∧ ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ G := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨fun ω => ?_, ?_⟩
  · rw [minibatch, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb']
    calc (b : ℝ)⁻¹ * ‖∑ i, gs i ω‖ ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, G := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hbd i ω)
      _ = G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · have i0 : Fin b := ⟨0, hb⟩
    have h2 := norm_condExp_le (μ := μ) (m := m) (gs i0)
    have h3 := ae_bdd_condExp_of_ae_bdd (μ := μ) (m := m) (R := G.toNNReal)
      (f := fun ω => ‖gs i0 ω‖) (Filter.Eventually.of_forall fun ω => by
        rw [abs_norm, Real.coe_toNNReal _ hG0]; exact hbd i0 ω)
    filter_upwards [hmean i0, h2, h3] with ω e1 e2 e3
    rw [← e1]
    calc ‖μ[gs i0 | m] ω‖ ≤ μ[fun ω => ‖gs i0 ω‖ | m] ω := e2
      _ ≤ |μ[fun ω => ‖gs i0 ω‖ | m] ω| := le_abs_self _
      _ ≤ G := by rw [Real.coe_toNNReal _ hG0] at e3; exact e3

/-- `minibatch_bounded` under the paper's almost-sure convention: if ass:bounded_sample_gradients
holds only almost surely (`‖g_{t,i}‖ ≤ G` a.e. for each `i`), then `‖g_t‖ ≤ G` a.e. and
`‖∇𝓛(w_t)‖ ≤ G` a.e. -/
theorem minibatch_bounded_ae [IsFiniteMeasure μ] {b : ℕ} (hb : 1 ≤ b) {gs : Fin b → Ω → E}
    {G : ℝ} (hG0 : 0 ≤ G) (hbd : ∀ i, ∀ᵐ ω ∂μ, ‖gs i ω‖ ≤ G) {grad : Ω → E}
    (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    (∀ᵐ ω ∂μ, ‖minibatch gs ω‖ ≤ G) ∧ ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ G := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hall : ∀ᵐ ω ∂μ, ∀ i, ‖gs i ω‖ ≤ G := ae_all_iff.2 hbd
  refine ⟨?_, ?_⟩
  · filter_upwards [hall] with ω hω
    rw [minibatch, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb']
    calc (b : ℝ)⁻¹ * ‖∑ i, gs i ω‖ ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, G := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hω i)
      _ = G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · have i0 : Fin b := ⟨0, hb⟩
    have h2 := norm_condExp_le (μ := μ) (m := m) (gs i0)
    have h3 := ae_bdd_condExp_of_ae_bdd (μ := μ) (m := m) (R := G.toNNReal)
      (f := fun ω => ‖gs i0 ω‖) (by
        filter_upwards [hbd i0] with ω hω
        rw [abs_norm, Real.coe_toNNReal _ hG0]; exact hω)
    filter_upwards [hmean i0, h2, h3] with ω e1 e2 e3
    rw [← e1]
    calc ‖μ[gs i0 | m] ω‖ ≤ μ[fun ω => ‖gs i0 ω‖ | m] ω := e2
      _ ≤ |μ[fun ω => ‖gs i0 ω‖ | m] ω| := le_abs_self _
      _ ≤ G := by rw [Real.coe_toNNReal _ hG0] at e3; exact e3

/-! ### Arbitrary probability spaces

On an arbitrary `Ω`, conditional independence of `X` and `Y` given `m` is expressed through
regular conditional distributions: the conditional law of the pair `(X, Y)` is a.s. the product
of the conditional laws (`condLaw`, see `EMA/Auxiliary/CondLaw.lean`). For standard Borel `Ω` this
is equivalent to Mathlib's `CondIndepFun` (`condIndepFun_iff_map_prod_eq_prod_map_map`); in
general it is the standard characterization of conditional independence of random vectors with
values in a standard Borel space. -/

/-- Product rule on an arbitrary measure space: if the conditional law of `(X, Y)` given `m` is
a.s. the product of the conditional laws, then `E[⟪X, Y⟫ | m] = ⟪E[X|m], E[Y|m]⟫` a.e. -/
theorem condExp_inner_of_condLaw_prod [IsFiniteMeasure μ] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hm : m ≤ m₀) {X Y : Ω → E} (hX : Measurable X)
    (hY : Measurable Y) (hXL : MemLp X 2 μ) (hYL : MemLp Y 2 μ)
    (hind : ∀ᵐ ω ∂μ, condLaw m (fun ω => (X ω, Y ω)) μ ω
      = (condLaw m X μ ω).prod (condLaw m Y μ ω)) :
    μ[fun ω => ⟪X ω, Y ω⟫ | m] =ᵐ[μ] fun ω => ⟪μ[X | m] ω, μ[Y | m] ω⟫ := by
  have hXi : Integrable X μ := hXL.integrable one_le_two
  have hYi : Integrable Y μ := hYL.integrable one_le_two
  have hXYm : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have hfin : StronglyMeasurable[m.prod inferInstance] (fun p : Ω × (E × E) => ⟪p.2.1, p.2.2⟫) := by
    let _ : MeasurableSpace Ω := m
    exact (continuous_inner.measurable.comp measurable_snd).stronglyMeasurable
  have hfid : StronglyMeasurable[m.prod inferInstance] (fun p : Ω × E => p.2) := by
    let _ : MeasurableSpace Ω := m
    exact measurable_snd.stronglyMeasurable
  have h1 := condExp_ae_eq_integral_condLaw hm hfin hXYm (integrable_inner_of_memLp hXL hYL)
  have h2 := condExp_ae_eq_integral_condLaw hm hfid hX hXi
  have h3 := condExp_ae_eq_integral_condLaw hm hfid hY hYi
  have hXk := ae_integrable_condLaw hm hfid hX hXi
  have hYk := ae_integrable_condLaw hm hfid hY hYi
  filter_upwards [h1, h2, h3, hind, hXk, hYk] with ω e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4]
  exact integral_inner_prod e5 e6

/-- `lem:minibatch_moments` on an arbitrary probability space (any `Ω`). Same hypotheses as
`minibatch_moments`, except that conditional independence of the sample gradients is expressed
through regular conditional distributions, and only pairwise: for `i ≠ j`, the conditional law of
`(g_{t,i}, g_{t,j})` given `𝓕_t` is a.s. the product of the conditional laws. This is implied by
"conditionally i.i.d. given `𝓕_t`". -/
theorem minibatch_moments_condLaw [IsFiniteMeasure μ] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hm : m ≤ m₀) {b : ℕ} (hb : 1 ≤ b) {gs : Fin b → Ω → E}
    (hmeas : ∀ i, Measurable (gs i)) (hL2 : ∀ i, MemLp (gs i) 2 μ)
    (hind : ∀ i j, i ≠ j → ∀ᵐ ω ∂μ, condLaw m (fun ω => (gs i ω, gs j ω)) μ ω
      = (condLaw m (gs i) μ ω).prod (condLaw m (gs j) μ ω))
    {grad : Ω → E} (hgrad : StronglyMeasurable[m] grad) (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    μ[fun ω => minibatch gs ω - grad ω | m] =ᵐ[μ] 0 ∧
    ∀ σ : ℝ, (∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2) →
      μ[fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2 / b := by
  have i0 : Fin b := ⟨0, hb⟩
  have hgL : MemLp grad 2 μ := ((hL2 i0).condExp (m := m) (by norm_num)).ae_eq (hmean i0)
  refine ⟨minibatch_unbiased hm hb (fun i => (hL2 i).integrable one_le_two) hgrad
    (hgL.integrable one_le_two) hmean, fun σ hvar => ?_⟩
  refine minibatch_variance_of_orthogonal hb hL2 hgL hvar fun i j hij => ?_
  -- cross term, as in `condExp_inner_centered_of_condIndep`
  have hgm : AEStronglyMeasurable[m] grad μ := hgrad.aestronglyMeasurable
  have iXY := integrable_inner_of_memLp (hL2 i) (hL2 j)
  have igX := integrable_inner_of_memLp hgL (hL2 i)
  have igY := integrable_inner_of_memLp hgL (hL2 j)
  have igg := integrable_inner_of_memLp hgL hgL
  have hpt : (fun ω => ⟪gs i ω - grad ω, gs j ω - grad ω⟫) =
      ((fun ω => ⟪gs i ω, gs j ω⟫) - ((fun ω => ⟪grad ω, gs i ω⟫) + fun ω => ⟪grad ω, gs j ω⟫))
        + fun ω => ⟪grad ω, grad ω⟫ := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, inner_sub_left, inner_sub_right,
      real_inner_comm (grad ω) (gs i ω)]
    ring
  rw [hpt]
  have e1 := condExp_add (m := m) (iXY.sub (igX.add igY)) igg
  have e2 := condExp_sub (m := m) iXY (igX.add igY)
  have e3 := condExp_add (m := m) igX igY
  have pXY := condExp_inner_of_condLaw_prod hm (hmeas i) (hmeas j) (hL2 i) (hL2 j) (hind i j hij)
  have pgX := condExp_inner_left_of_measurable hgL hgm (hL2 i)
  have pgY := condExp_inner_left_of_measurable hgL hgm (hL2 j)
  have hgg : StronglyMeasurable[m] (fun ω => ⟪grad ω, grad ω⟫) := hgrad.inner hgrad
  have pgg : μ[fun ω => ⟪grad ω, grad ω⟫ | m] = fun ω => ⟪grad ω, grad ω⟫ :=
    condExp_of_stronglyMeasurable hm hgg igg
  filter_upwards [e1, e2, e3, pXY, pgX, pgY, hmean i, hmean j] with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, h5, h6, pgg, h7, h8]
  simp

end

end EMA
