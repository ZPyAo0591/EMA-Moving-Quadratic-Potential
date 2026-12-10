/-
Regular conditional distributions given a sub-σ-algebra, on an arbitrary measure space.

For a finite measure space `(Ω, mΩ, μ)`, a sub-σ-algebra `m ≤ mΩ`, and a random element
`g : Ω → β` with values in a standard Borel space, `condLaw m g μ := condDistrib g id μ` with
`id : (Ω, mΩ) → (Ω, m)` is a Markov kernel from `(Ω, m)` to `β`: a regular conditional
distribution of `g` given `m`. No assumption on `Ω` is needed.

* `condExp_ae_eq_integral_condLaw` : `E[f(·, g) | m](ω) = ∫ f(ω, y) d(condLaw m g μ ω)(y)` a.e.
  for `f` jointly `m ⊗ Borel`-measurable with `f(·, g) ∈ L¹`.
* `ae_integrable_condLaw` : `f(ω, ·)` is `condLaw m g μ ω`-integrable for a.e. `ω`.
-/
import Mathlib

namespace EMA

open MeasureTheory ProbabilityTheory

noncomputable section

variable {Ω β : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- Regular conditional distribution of `g` given the sub-σ-algebra `m`:
`condDistrib g id μ` with `id : (Ω, mΩ) → (Ω, m)`. -/
def condLaw (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (g : Ω → β) (μ : Measure Ω)
    [IsFiniteMeasure μ] : @Kernel Ω β m _ :=
  @condDistrib Ω Ω β _ _ _ mΩ m g id μ _

instance (g : Ω → β) : IsMarkovKernel (condLaw m g μ) := by
  unfold condLaw; infer_instance

/-- Disintegration: for `f` jointly `m ⊗ Borel`-measurable with `f(·, g) ∈ L¹`,
`E[f(·, g) | m](ω) = ∫ f(ω, y) d(condLaw m g μ ω)(y)` a.e. -/
lemma condExp_ae_eq_integral_condLaw (hm : m ≤ mΩ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : Ω × β → F}
    (hf : StronglyMeasurable[m.prod inferInstance] f) {g : Ω → β} (hg : Measurable g)
    (hint : Integrable (fun ω => f (ω, g ω)) μ) :
    μ[fun ω => f (ω, g ω) | m] =ᵐ[μ] fun ω => ∫ y, f (ω, y) ∂condLaw m g μ ω := by
  have hX : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have h := condExp_prod_ae_eq_integral_condDistrib (mβ := m) (μ := μ) (X := id) (Y := g) hX
    hg.aemeasurable hf hint
  rw [MeasurableSpace.comap_id] at h
  exact h

/-- Conditional integrability: `f(ω, ·)` is integrable under `condLaw m g μ ω` for a.e. `ω`. -/
lemma ae_integrable_condLaw (hm : m ≤ mΩ) {F : Type*} [NormedAddCommGroup F]
    {f : Ω × β → F} (hf : StronglyMeasurable[m.prod inferInstance] f) {g : Ω → β}
    (hg : Measurable g) (hint : Integrable (fun ω => f (ω, g ω)) μ) :
    ∀ᵐ ω ∂μ, Integrable (fun y => f (ω, y)) (condLaw m g μ ω) := by
  have hX : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have hXa : @AEMeasurable Ω Ω m mΩ id μ := ⟨id, hX, ae_eq_refl _⟩
  have hXY : @AEMeasurable Ω (Ω × β) (m.prod inferInstance) mΩ (fun a => (id a, g a)) μ :=
    ⟨fun a => (id a, g a), hX.prodMk hg, ae_eq_refl _⟩
  have hint' : Integrable f
      (@Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun a => (id a, g a)) μ) :=
    (@integrable_map_measure Ω F mΩ μ _ _ (Ω × β) (m.prod inferInstance)
      (fun a => (id a, g a)) f hf.aestronglyMeasurable hXY).2 hint
  exact Integrable.condDistrib_ae (mβ := m) hXa hg.aemeasurable hint'

end

end EMA
