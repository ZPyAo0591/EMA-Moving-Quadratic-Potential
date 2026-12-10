/-
Product rule for conditionally independent square-integrable random vectors.

Setting: `Ω` a standard Borel space (Mathlib's conditional independence `CondIndepFun` is
defined through the regular conditional kernel `condExpKernel`, which needs this), a finite
measure `μ`, a sub-σ-algebra `m ≤ mΩ`, and `E` a separable complete real inner product space with
its Borel σ-algebra (paper: `ℝ^d`).

* `condExp_inner_of_condIndepFun` : if `X ⟂ Y | m` and `X, Y ∈ L²`, then
  `E[⟪X, Y⟫ | m] = ⟪E[X | m], E[Y | m]⟫` a.e.
-/
import EMA.Auxiliary.ConditionalMoments

namespace EMA

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- `∫∫ ⟪x, y⟫ d(P ⊗ Q) = ⟪∫ x dP, ∫ y dQ⟫` for integrable identity maps. -/
lemma integral_inner_prod {P Q : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : Integrable (fun x : E => x) P) (hQ : Integrable (fun y : E => y) Q) :
    ∫ p, ⟪p.1, p.2⟫ ∂(P.prod Q) = ⟪∫ x, x ∂P, ∫ y, y ∂Q⟫ := by
  have hint : Integrable (fun p : E × E => ⟪p.1, p.2⟫) (P.prod Q) := by
    have h := hP.norm.mul_prod hQ.norm
    refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  rw [integral_prod _ hint]
  simp_rw [integral_inner hQ]
  have : (fun x : E => ⟪x, ∫ y, y ∂Q⟫) = fun x => ⟪∫ y, y ∂Q, x⟫ := by
    funext x; exact real_inner_comm _ _
  rw [this, integral_inner hP, real_inner_comm]

/-- Product rule: for conditionally independent (given `m`) measurable `X, Y ∈ L²`,
`E[⟪X, Y⟫ | m] = ⟪E[X|m], E[Y|m]⟫` almost everywhere. -/
theorem condExp_inner_of_condIndepFun (hm : m ≤ mΩ) {X Y : Ω → E} (hX : Measurable X)
    (hY : Measurable Y) (hXL : MemLp X 2 μ) (hYL : MemLp Y 2 μ)
    (hind : CondIndepFun m hm X Y μ) :
    μ[fun ω => ⟪X ω, Y ω⟫ | m] =ᵐ[μ] fun ω => ⟪μ[X | m] ω, μ[Y | m] ω⟫ := by
  set κ := condExpKernel μ m
  have hXi : Integrable X μ := hXL.integrable (by norm_num)
  have hYi : Integrable Y μ := hYL.integrable (by norm_num)
  have hXYi : Integrable (fun ω => ⟪X ω, Y ω⟫) μ := integrable_inner_of_memLp hXL hYL
  have h1 := condExp_ae_eq_integral_condExpKernel hm hXYi
  have h2 := condExp_ae_eq_integral_condExpKernel hm hXi
  have h3 := condExp_ae_eq_integral_condExpKernel hm hYi
  have hlaw := (condIndepFun_iff_map_prod_eq_prod_map_map (hm' := hm) hX hY).1 hind
  have hlaw' : ∀ᵐ ω ∂μ, κ.map (fun ω => (X ω, Y ω)) ω = (κ.map X ×ₖ κ.map Y) ω :=
    ae_of_ae_trim hm hlaw
  have hXk := hXi.condExpKernel_ae (m := m)
  have hYk := hYi.condExpKernel_ae (m := m)
  filter_upwards [h1, h2, h3, hlaw', hXk, hYk] with ω e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3]
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have hPX : Integrable (fun x : E => x) ((κ ω).map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).2 e5
  have hPY : Integrable (fun y : E => y) ((κ ω).map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).2 e6
  rw [Kernel.map_apply _ hXY, Kernel.prod_apply, Kernel.map_apply _ hX,
    Kernel.map_apply _ hY] at e4
  calc ∫ ω', ⟪X ω', Y ω'⟫ ∂κ ω
      = ∫ p, ⟪p.1, p.2⟫ ∂((κ ω).map fun ω => (X ω, Y ω)) := by
        rw [integral_map hXY.aemeasurable (by fun_prop)]
    _ = ∫ p, ⟪p.1, p.2⟫ ∂(((κ ω).map X).prod ((κ ω).map Y)) := by rw [e4]
    _ = ⟪∫ x, x ∂(κ ω).map X, ∫ y, y ∂(κ ω).map Y⟫ := integral_inner_prod hPX hPY
    _ = ⟪∫ ω', X ω' ∂κ ω, ∫ ω', Y ω' ∂κ ω⟫ := by
        rw [integral_map (f := fun x : E => x) hX.aemeasurable aestronglyMeasurable_id,
          integral_map (f := fun x : E => x) hY.aemeasurable aestronglyMeasurable_id]

end

end EMA
