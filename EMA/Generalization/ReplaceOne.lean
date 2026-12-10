/-
`lem:replace_one` (appendix E, "Replace-one generalization identity").

Probability model: a seed `θ ∈ Θ` with law `Q` (the algorithmic randomness), a dataset
`S = (Z_1, …, Z_N) ∈ 𝒵^N` with law `P^N`, and independent copies `Z' = (Z'_1, …, Z'_N)` with law
`P^N`; jointly `Q ⊗ (P^N ⊗ P^N)`, so the algorithmic randomness is independent of the data.
`S_i = update S i Z'_i` replaces `Z_i` by its independent copy. The algorithm output is
`a θ S ∈ W` (same seed for `S` and `S_i`, the canonical coupling).

* `measurePreserving_swapCoord` : exchanging `Z_i` and `Z'_i` preserves `P^N ⊗ P^N`.
* `replace_one` : `eq:replace_one`,
  `E[𝓛_P(a(S)) - 𝓛_S(a(S))] = N⁻¹ ∑_i E[ℓ(a(S_i); Z_i) - ℓ(a(S); Z_i)]`.

"Integrable losses" is formalized as integrability of `(θ, S, z) ↦ ℓ(a θ S; z)` under
`Q ⊗ P^N ⊗ P` (population loss) and of `(θ, S) ↦ ℓ(a θ S; Z_i)` under `Q ⊗ P^N` (training loss,
each `i`). The second is not implied by the first because `a θ S` may depend on `Z_i`.
-/
import EMA.Generalization.Defs
import EMA.Auxiliary.MeasurePreserving

namespace EMA

open MeasureTheory ProbabilityTheory Finset

noncomputable section

variable {Θ 𝒵 W : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N : ℕ}

/-- Exchange the `i`-th sample of the dataset with the `i`-th independent copy. -/
def swapCoord (i : Fin N) (x : (Fin N → 𝒵) × (Fin N → 𝒵)) : (Fin N → 𝒵) × (Fin N → 𝒵) :=
  (Function.update x.1 i (x.2 i), Function.update x.2 i (x.1 i))

lemma measurePreserving_swapCoord (P : Measure 𝒵) [IsProbabilityMeasure P] (i : Fin N) :
    MeasurePreserving (swapCoord i)
      ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P))
      ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P)) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow 𝒵 𝒵 (Fin N) (fun _ => P) (fun _ => P)
  let g : Fin N → 𝒵 × 𝒵 → 𝒵 × 𝒵 := fun k => if k = i then Prod.swap else id
  have hg : ∀ k, MeasurePreserving (g k) (P.prod P) (P.prod P) := by
    intro k
    by_cases hk : k = i
    · simp only [g, hk, ite_true]; exact Measure.measurePreserving_swap
    · simp only [g, hk, ite_false]; exact MeasurePreserving.id _
  have hpi := measurePreserving_pi (fun _ => P.prod P) (fun _ => P.prod P) hg
  have hcomp := he.comp (hpi.comp he.symm)
  convert hcomp using 1
  funext x
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · by_cases hk : k = i
    · subst hk
      simp [swapCoord, g, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    · simp [swapCoord, g, hk, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  · by_cases hk : k = i
    · subst hk
      simp [swapCoord, g, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    · simp [swapCoord, g, hk, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]

/-- `lem:replace_one` (`eq:replace_one`). Seed `θ ∼ Q`, dataset `S ∼ P^N`, copies `Z' ∼ P^N`,
all independent; `N ≥ 1`. -/
theorem replace_one [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵)
    [IsProbabilityMeasure P] (a : Θ → (Fin N → 𝒵) → W) (ℓ : W → 𝒵 → ℝ)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (a p.1.1 p.1.2) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (a p.1 p.2) (p.2 i))
      (Q.prod (Measure.pi fun _ : Fin N => P))) :
    ∫ ω, (popRisk P ℓ (a ω.1 ω.2.1) - empRisk ℓ ω.2.1 (a ω.1 ω.2.1))
        ∂(Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P)))
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, (ℓ (a ω.1 (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i)
          - ℓ (a ω.1 ω.2.1) (ω.2.1 i))
        ∂(Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P))) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set μS := Measure.pi fun _ : Fin N => P with hμS
  set ν := Q.prod (μS.prod μS) with hν
  set F : (Θ × (Fin N → 𝒵)) × 𝒵 → ℝ := fun p => ℓ (a p.1.1 p.1.2) p.2 with hFdef
  -- projections
  have hassoc : MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ((ω.1, ω.2.1), ω.2.2)) ν ((Q.prod μS).prod μS) :=
    (measurePreserving_prodAssoc Q μS μS).symm MeasurableEquiv.prodAssoc
  have hproj : MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) => (ω.1, ω.2.1))
      ν (Q.prod μS) := measurePreserving_fst.comp hassoc
  have hπ : ∀ i : Fin N, MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ((ω.1, ω.2.1), ω.2.2 i)) ν ((Q.prod μS).prod P) := fun i =>
    ((MeasurePreserving.id (Q.prod μS)).prod (measurePreserving_eval (fun _ : Fin N => P) i)).comp
      hassoc
  have hτ : ∀ i : Fin N, MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      (ω.1, swapCoord i ω.2)) ν ν := fun i =>
    (MeasurePreserving.id Q).prod (measurePreserving_swapCoord P i)
  -- population term
  have hK : Integrable (fun x : Θ × (Fin N → 𝒵) => ∫ z, F (x, z) ∂P) (Q.prod μS) :=
    hF.integral_prod_left
  have hpop : ∫ ω, popRisk P ℓ (a ω.1 ω.2.1) ∂ν = ∫ p, F p ∂((Q.prod μS).prod P) := by
    rw [integral_prod F hF]
    exact integral_comp_mp hproj hK.aestronglyMeasurable
  have hpopI : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      popRisk P ℓ (a ω.1 ω.2.1)) ν := integrable_comp_mp hproj hK
  -- replaced terms
  have hrep : ∀ i : Fin N, ∫ ω, ℓ (a ω.1 (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i) ∂ν
      = ∫ p, F p ∂((Q.prod μS).prod P) := by
    intro i
    have hH : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
        F ((ω.1, ω.2.1), ω.2.2 i)) ν := integrable_comp_mp (hπ i) hF
    have h1 : (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
        ℓ (a ω.1 (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i))
        = fun ω => (fun ω' : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) => F ((ω'.1, ω'.2.1), ω'.2.2 i))
            (ω.1, swapCoord i ω.2) := by
      funext ω
      simp [hFdef, swapCoord]
    rw [h1, integral_comp_mp (hτ i) hH.aestronglyMeasurable]
    exact integral_comp_mp (hπ i) hF.aestronglyMeasurable
  have hrepI : ∀ i : Fin N, Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ℓ (a ω.1 (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i)) ν := by
    intro i
    have hH : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
        F ((ω.1, ω.2.1), ω.2.2 i)) ν := integrable_comp_mp (hπ i) hF
    have := integrable_comp_mp (hτ i) hH
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [hFdef, swapCoord]
  have hFiν : ∀ i : Fin N, Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ℓ (a ω.1 ω.2.1) (ω.2.1 i)) ν := fun i => integrable_comp_mp hproj (hFi i)
  -- empirical term
  have hemp : ∫ ω, empRisk ℓ ω.2.1 (a ω.1 ω.2.1) ∂ν
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, ℓ (a ω.1 ω.2.1) (ω.2.1 i) ∂ν := by
    simp only [empRisk]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hFiν i]
  have hempI : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      empRisk ℓ ω.2.1 (a ω.1 ω.2.1)) ν := by
    simp only [empRisk]
    exact (integrable_finsetSum _ fun i _ => hFiν i).const_mul _
  rw [integral_sub hpopI hempI, hpop, hemp]
  simp_rw [integral_sub (hrepI _) (hFiν _), hrep, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
  field_simp

end

end EMA
