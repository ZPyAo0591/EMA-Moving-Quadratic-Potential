/-
Small change-of-variables helpers along measure-preserving maps (not necessarily embeddings).

* `integral_comp_mp` : `∫ g ∘ f dμ = ∫ g dν` for `f` measure preserving and `g` a.e.-strongly
  measurable w.r.t. `ν`.
* `integrable_comp_mp` : integrability is preserved by precomposition.
-/
import Mathlib

namespace EMA

open MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β}

/-- Change of variables along a measure-preserving map for an a.e.-strongly measurable integrand. -/
lemma integral_comp_mp (hf : MeasurePreserving f μ ν) {g : β → ℝ}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

lemma integrable_comp_mp (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun x => g (f x)) μ := by
  rw [← memLp_one_iff_integrable] at hg ⊢
  exact hg.comp_measurePreserving hf

end EMA
