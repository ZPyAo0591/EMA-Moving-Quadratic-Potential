/-
`eq:update_sampling_variance` (appendix B, proof of `prop:tracking_fluctuations`):
`tr Cov(u_t | 𝓕_t) ≤ κ_t² σ_t²` from ass:gradient_variance and ass:update_sensitivity.

Setting. `(Ω, mΩ, μ)` is an arbitrary finite measure space (a probability space in the
applications) and `m ≤ mΩ` is `𝓕_t`. `E` is a separable real Hilbert space with its Borel
σ-algebra (paper: `ℝ^d`), hence standard Borel. For a random vector `g : Ω → E`,
`condLaw m g μ := condDistrib g id μ`, where `id : (Ω, mΩ) → (Ω, m)`, is a regular conditional
distribution of `g` given `𝓕_t`: a Markov kernel `ω ↦ condLaw m g μ ω`, `𝓕_t`-measurable in `ω`,
with `E[f(·, g) | 𝓕_t](ω) = ∫ f(ω, y) d(condLaw m g μ ω)(y)` a.e. for every jointly
(`𝓕_t ⊗ Borel`)-measurable integrand `f`. Its (topological) support is the paper's "conditional
support of `g_t`".

ass:update_sensitivity is encoded literally: `u_t = 𝒜_t(g_t)` with `𝒜_t(g) = A(s, g)`, where
`A : S × E → E` is jointly measurable and `s` is the `𝓕_t`-measurable optimizer state (any
measurable space `S`). For a.e. `ω`, `‖A(s ω, x) - A(s ω, y)‖ ≤ κ_t ‖x - y‖` for all `x, y` in the
conditional support of `g_t`.

The paper's argument uses a conditionally independent copy on an enlarged space. Here the
conditional variance is computed under `condLaw m g μ ω`, and the copy is the second factor of
the product of this law with itself.

* `integral_prod_norm_sub_sq` : `∫∫ ‖X ω₁ - X ω₂‖² d(ν⊗ν) = 2(∫‖X‖² dν - ‖∫X dν‖²)`.
* `variance_le_of_pairwise` : pairwise Lipschitz comparison of variances.
* `condExp_ae_eq_integral_condLaw` (in `EMA/Auxiliary/CondLaw.lean`) : disintegration of
  `E[f(·, g) | 𝓕_t]`.
* `condVar_ae_eq_condLaw` : `E[‖F(·,g) - E[F(·,g)|𝓕]‖² | 𝓕](ω)` is the variance of `F(ω, ·)`
  under `condLaw m g μ ω`.
* `update_sampling_variance` : `eq:update_sampling_variance`.
* `update_sampling_variance_ae` : the same when `u = A(s, g)` holds only almost surely.
-/
import EMA.Auxiliary.CondIndepProduct
import EMA.Auxiliary.CondLaw

namespace EMA

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section PairVariance

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

lemma integrable_prod_norm_sub_sq {X : α → E} (hX : MemLp X 2 ν) :
    Integrable (fun p : α × α => ‖X p.1 - X p.2‖ ^ 2) (ν.prod ν) := by
  have h2 : Integrable (fun ω => ‖X ω‖ ^ 2) ν := integrable_norm_sq_of_memLp hX
  have hsm : AEStronglyMeasurable (fun p : α × α => X p.1 - X p.2) (ν.prod ν) :=
    hX.aestronglyMeasurable.comp_fst.sub hX.aestronglyMeasurable.comp_snd
  have i12 : Integrable (fun p : α × α => 2 * (‖X p.1‖ ^ 2 + ‖X p.2‖ ^ 2)) (ν.prod ν) :=
    ((h2.comp_fst ν).add (h2.comp_snd ν)).const_mul 2
  refine i12.mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := norm_sub_le (X p.1) (X p.2)
  nlinarith [norm_nonneg (X p.1), norm_nonneg (X p.2), norm_nonneg (X p.1 - X p.2),
    sq_nonneg (‖X p.1‖ - ‖X p.2‖)]

/-- `∫∫ ‖X ω₁ - X ω₂‖² d(ν⊗ν) = 2 (∫ ‖X‖² dν - ‖∫ X dν‖²)` for `X ∈ L²(ν)`. -/
lemma integral_prod_norm_sub_sq {X : α → E} (hX : MemLp X 2 ν) :
    ∫ p, ‖X p.1 - X p.2‖ ^ 2 ∂(ν.prod ν) = 2 * (∫ ω, ‖X ω‖ ^ 2 ∂ν - ‖∫ ω, X ω ∂ν‖ ^ 2) := by
  have hXi : Integrable X ν := hX.integrable one_le_two
  have h2 : Integrable (fun ω => ‖X ω‖ ^ 2) ν := integrable_norm_sq_of_memLp hX
  have hin : Integrable (fun p : α × α => ⟪X p.1, X p.2⟫) (ν.prod ν) := by
    refine (hXi.norm.mul_prod hXi.norm).mono'
      (hX.aestronglyMeasurable.comp_fst.inner hX.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hpt : (fun p : α × α => ‖X p.1 - X p.2‖ ^ 2)
      = fun p => (‖X p.1‖ ^ 2 + ‖X p.2‖ ^ 2) - 2 * ⟪X p.1, X p.2⟫ := by
    funext p; rw [norm_sub_sq_real]; ring
  have i1 : Integrable (fun p : α × α => ‖X p.1‖ ^ 2) (ν.prod ν) := h2.comp_fst (ν := ν)
  have i2 : Integrable (fun p : α × α => ‖X p.2‖ ^ 2) (ν.prod ν) := h2.comp_snd (μ := ν)
  have i12 : Integrable (fun p : α × α => ‖X p.1‖ ^ 2 + ‖X p.2‖ ^ 2) (ν.prod ν) := i1.add i2
  have i3 : Integrable (fun p : α × α => 2 * ⟪X p.1, X p.2⟫) (ν.prod ν) := hin.const_mul 2
  rw [hpt, integral_sub i12 i3, integral_add i1 i2, integral_const_mul]
  have e1 : ∫ p : α × α, ‖X p.1‖ ^ 2 ∂(ν.prod ν) = ∫ ω, ‖X ω‖ ^ 2 ∂ν := by
    rw [integral_fun_fst (fun ω => ‖X ω‖ ^ 2), probReal_univ, one_smul]
  have e2 : ∫ p : α × α, ‖X p.2‖ ^ 2 ∂(ν.prod ν) = ∫ ω, ‖X ω‖ ^ 2 ∂ν := by
    rw [integral_fun_snd (fun ω => ‖X ω‖ ^ 2), probReal_univ, one_smul]
  have e3 : ∫ p : α × α, ⟪X p.1, X p.2⟫ ∂(ν.prod ν) = ⟪∫ ω, X ω ∂ν, ∫ ω, X ω ∂ν⟫ := by
    rw [integral_prod _ hin]
    simp_rw [integral_inner hXi]
    have : (fun x => ⟪X x, ∫ ω, X ω ∂ν⟫) = fun x => ⟪∫ ω, X ω ∂ν, X x⟫ := by
      funext x; exact real_inner_comm _ _
    rw [this, integral_inner hXi, real_inner_comm]
  rw [e1, e2, e3, real_inner_self_eq_norm_sq]
  ring

/-- Pairwise comparison of variances: if `‖Y ω₁ - Y ω₂‖ ≤ c ‖X ω₁ - X ω₂‖` for `ν⊗ν`-a.e. pair,
then `Var_ν(Y) ≤ c² Var_ν(X)` (trace variances). -/
lemma variance_le_of_pairwise {X Y : α → E} (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ᵐ p ∂(ν.prod ν), ‖Y p.1 - Y p.2‖ ≤ c * ‖X p.1 - X p.2‖) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂ν - ‖∫ ω, Y ω ∂ν‖ ^ 2 ≤ c ^ 2 * (∫ ω, ‖X ω‖ ^ 2 ∂ν - ‖∫ ω, X ω ∂ν‖ ^ 2) := by
  have hmono : ∫ p, ‖Y p.1 - Y p.2‖ ^ 2 ∂(ν.prod ν) ≤ ∫ p, c ^ 2 * ‖X p.1 - X p.2‖ ^ 2 ∂(ν.prod ν) :=
    integral_mono_ae (integrable_prod_norm_sub_sq hY)
      ((integrable_prod_norm_sub_sq hX).const_mul _) (h.mono fun p hp => by
        show ‖Y p.1 - Y p.2‖ ^ 2 ≤ c ^ 2 * ‖X p.1 - X p.2‖ ^ 2
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp 2)
  rw [integral_const_mul, integral_prod_norm_sub_sq hX, integral_prod_norm_sub_sq hY] at hmono
  linarith

end PairVariance

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The conditional (trace) variance is the variance under the conditional law:
`E[‖F(·,g) - E[F(·,g)|m]‖² | m](ω) = ∫ ‖F(ω,y)‖² dν_ω - ‖∫ F(ω,y) dν_ω‖²` a.e.,
`ν_ω = condLaw m g μ ω`. -/
lemma condVar_ae_eq_condLaw (hm : m ≤ mΩ) {F : Ω × E → E}
    (hF : StronglyMeasurable[m.prod inferInstance] F) {g : Ω → E} (hg : Measurable g)
    (hL : MemLp (fun ω => F (ω, g ω)) 2 μ) :
    ∀ᵐ ω ∂μ, μ[fun ω => ‖F (ω, g ω) - μ[fun ω => F (ω, g ω) | m] ω‖ ^ 2 | m] ω
      = ∫ y, ‖F (ω, y)‖ ^ 2 ∂condLaw m g μ ω - ‖∫ y, F (ω, y) ∂condLaw m g μ ω‖ ^ 2 := by
  have h0 : MemLp (fun _ : Ω => (0 : E)) 2 μ := MemLp.zero
  have hdec := conditional_quadratic_decomposition hm hL h0 stronglyMeasurable_const
  have hF2 : StronglyMeasurable[m.prod inferInstance] (fun p : Ω × E => ‖F p‖ ^ 2) :=
    hF.norm.pow 2
  have h1 := condExp_ae_eq_integral_condLaw hm hF2 hg (integrable_norm_sq_of_memLp hL)
  have h2 := condExp_ae_eq_integral_condLaw hm hF hg (hL.integrable one_le_two)
  filter_upwards [hdec, h1, h2] with ω e0 e1 e2
  simp only [sub_zero] at e0
  rw [← e1, ← e2, e0]
  ring

/-- `eq:update_sampling_variance`. Under ass:gradient_variance (`E[‖g - E[g|𝓕_t]‖² | 𝓕_t] ≤ σ_t²`)
and ass:update_sensitivity (`u_t = A(s, g_t)` with `𝓕_t`-measurable state `s`, `A` jointly
measurable, and `A(s ω, ·)` `κ_t`-Lipschitz on the conditional support of `g_t` for a.e. `ω`):
`tr Cov(u_t | 𝓕_t) = E[‖u_t - E[u_t|𝓕_t]‖² | 𝓕_t] ≤ κ_t² σ_t²` a.e. -/
theorem update_sampling_variance (hm : m ≤ mΩ) {S : Type*} [MeasurableSpace S]
    {s : Ω → S} (hs : Measurable[m] s) {A : S × E → E} (hA : Measurable A) {g : Ω → E}
    (hg : Measurable g) (hgL : MemLp g 2 μ) (huL : MemLp (fun ω => A (s ω, g ω)) 2 μ)
    {κt σt : ℝ} (hκ : 0 ≤ κt)
    (hsens : ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw m g μ ω).support, ∀ y ∈ (condLaw m g μ ω).support,
      ‖A (s ω, x) - A (s ω, y)‖ ≤ κt * ‖x - y‖)
    (hvar : μ[fun ω => ‖g ω - μ[g | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σt ^ 2) :
    μ[fun ω => ‖A (s ω, g ω) - μ[fun ω => A (s ω, g ω) | m] ω‖ ^ 2 | m]
      ≤ᵐ[μ] fun _ => κt ^ 2 * σt ^ 2 := by
  -- the update and the gradient as `m ⊗ Borel`-measurable functions of `(ω, g ω)`
  have hFu : StronglyMeasurable[m.prod inferInstance] (fun p : Ω × E => A (s p.1, p.2)) := by
    let _ : MeasurableSpace Ω := m
    exact (hA.comp ((hs.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hFg : StronglyMeasurable[m.prod inferInstance] (fun p : Ω × E => p.2) := by
    let _ : MeasurableSpace Ω := m
    exact measurable_snd.stronglyMeasurable
  have hku := ae_integrable_condLaw (μ := μ) hm (f := fun p : Ω × E => ‖A (s p.1, p.2)‖ ^ 2)
    (hFu.norm.pow 2) hg (integrable_norm_sq_of_memLp huL)
  have hkg := ae_integrable_condLaw (μ := μ) hm (f := fun p : Ω × E => ‖p.2‖ ^ 2)
    (hFg.norm.pow 2) hg (integrable_norm_sq_of_memLp hgL)
  filter_upwards [condVar_ae_eq_condLaw hm hFu hg huL, condVar_ae_eq_condLaw hm hFg hg hgL,
    hsens, hvar, hku, hkg] with ω eu eg hlip hv iu ig
  set ν := condLaw m g μ ω
  rw [eu]
  rw [eg] at hv
  have hφ : Measurable fun y : E => A (s ω, y) := hA.comp (measurable_const.prodMk measurable_id)
  have hgν : MemLp (fun y : E => y) 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ig
  have huν : MemLp (fun y : E => A (s ω, y)) 2 ν :=
    (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).2 iu
  -- `ν`-a.e. point lies in the conditional support
  have hsupp : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
  have hpair : ∀ᵐ p ∂(ν.prod ν), ‖A (s ω, p.1) - A (s ω, p.2)‖ ≤ κt * ‖p.1 - p.2‖ := by
    have h1 : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ ν.support := Measure.quasiMeasurePreserving_fst.ae hsupp
    have h2 : ∀ᵐ p ∂(ν.prod ν), p.2 ∈ ν.support := Measure.quasiMeasurePreserving_snd.ae hsupp
    filter_upwards [h1, h2] with p hp1 hp2
    exact hlip _ hp1 _ hp2
  have hcmp := variance_le_of_pairwise hgν huν hκ hpair
  calc ∫ y, ‖A (s ω, y)‖ ^ 2 ∂ν - ‖∫ y, A (s ω, y) ∂ν‖ ^ 2
      ≤ κt ^ 2 * (∫ y, ‖y‖ ^ 2 ∂ν - ‖∫ y, y ∂ν‖ ^ 2) := hcmp
    _ ≤ κt ^ 2 * σt ^ 2 := mul_le_mul_of_nonneg_left hv (sq_nonneg _)

/-- `eq:update_sampling_variance` under the paper's almost-sure convention ("stochastic assumptions
and conditional relations hold almost surely", appendix A): the update relation `u = A(s, g)` is
only required `μ`-a.e. The conclusion is for `u` itself. -/
theorem update_sampling_variance_ae (hm : m ≤ mΩ) {S : Type*} [MeasurableSpace S]
    {s : Ω → S} (hs : Measurable[m] s) {A : S × E → E} (hA : Measurable A) {g : Ω → E}
    (hg : Measurable g) (hgL : MemLp g 2 μ) {u : Ω → E} (hu : MemLp u 2 μ)
    (hupd : u =ᵐ[μ] fun ω => A (s ω, g ω))
    {κt σt : ℝ} (hκ : 0 ≤ κt)
    (hsens : ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw m g μ ω).support, ∀ y ∈ (condLaw m g μ ω).support,
      ‖A (s ω, x) - A (s ω, y)‖ ≤ κt * ‖x - y‖)
    (hvar : μ[fun ω => ‖g ω - μ[g | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σt ^ 2) :
    μ[fun ω => ‖u ω - μ[u | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => κt ^ 2 * σt ^ 2 := by
  have huL : MemLp (fun ω => A (s ω, g ω)) 2 μ := hu.ae_eq hupd
  have h := update_sampling_variance hm hs hA hg hgL huL hκ hsens hvar
  have hc : μ[u | m] =ᵐ[μ] μ[fun ω => A (s ω, g ω) | m] := condExp_congr_ae hupd
  have hin : (fun ω => ‖u ω - μ[u | m] ω‖ ^ 2)
      =ᵐ[μ] fun ω => ‖A (s ω, g ω) - μ[fun ω => A (s ω, g ω) | m] ω‖ ^ 2 := by
    filter_upwards [hupd, hc] with ω h1 h2
    rw [h1, h2]
  exact (condExp_congr_ae hin).trans_le h

end

end EMA
