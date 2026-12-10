/-
`thm:independent_exposure_bound`, clause "Moreover, `|γ̃_T| ≤ 2AαG ∑_{k<T} h_k / N`" for projected
minibatch SGD.

Replace-one model as in `lem:replace_one`: a data-independent seed `θ ∼ Q` (which fixes the
initialization `w₀ θ ∈ W` and the minibatch schedule `sched θ t l ∈ Fin N`; independent uniform
sampling with replacement is one instance, but any data-independent schedule works), the dataset
`S ∼ P^N`, and independent copies `Z' ∼ P^N`; `γ̃_T = E[𝓛_P(w̃_T) - 𝓛_S(w̃_T)]`.

* `measurable_psgd` : the iterates are jointly measurable in `(θ, S)`.
* `exposure_expected_gap` : `|γ̃_T| ≤ 2AαG ∑_{k<T} h_k / N`, `h_k = responseKernel β r k`,
  `r = (1 - 2αλ + α²L²)^{1/2}`.
-/
import EMA.Generalization.ProjectedSGD

namespace EMA

open MeasureTheory Finset
open scoped RealInnerProductSpace

noncomputable section

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
lemma measurable_select {j : Θ → Fin N} (hj : Measurable j) :
    Measurable fun p : Θ × (Fin N → 𝒵) => p.2 (j p.1) := by
  have h : Measurable fun q : (Fin N → 𝒵) × Fin N => q.1 q.2 :=
    measurable_from_prod_countable_left fun y => measurable_pi_apply y
  exact h.comp (measurable_snd.prodMk (hj.comp measurable_fst))

lemma measurable_psgd {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2) (α : ℝ)
    {w₀ : Θ → E} (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) (t : ℕ) :
    Measurable fun p : Θ × (Fin N → 𝒵) => psgd W grad α (w₀ p.1) (sched p.1) p.2 t := by
  induction t with
  | zero => exact hw₀.comp measurable_fst
  | succ t ih =>
    have hbg : Measurable fun p : Θ × (Fin N → 𝒵) =>
        batchGrad grad p.2 (sched p.1 t) (psgd W grad α (w₀ p.1) (sched p.1) p.2 t) := by
      unfold batchGrad
      refine Measurable.const_smul ?_ _
      refine Finset.measurable_sum _ fun l _ => ?_
      exact hgrad.comp (ih.prodMk (measurable_select (hsched t l)))
    exact (lipschitzWith_metricProj hne hcl hcv).continuous.measurable.comp
      (ih.sub (hbg.const_smul α))

/-- **`thm:independent_exposure_bound`, expectation clause**: `|γ̃_T| ≤ 2AαG ∑_{k<T} h_k / N`.

Hypotheses (the minibatch specialization of the theorem): `W` closed, convex, nonempty; projected
minibatch SGD with data-independent initialization `w₀ θ ∈ W`, learning rate `α ≥ 0`, batch size
`b ≥ 1`, and a data-independent schedule; per-sample gradients with `‖∇ℓ(w;z)‖ ≤ G`,
`L`-Lipschitz and `λ`-strongly monotone on `W`; `ℓ(·;z)` `A`-Lipschitz on `W` and `0 ≤ ℓ ≤ B` on
`W`; all maps measurable; `0 < β < 1`. The paper's `0 < λ ≤ L` and `α ≤ λ/L²` are not needed
for this clause (they make `r < 1`). -/
theorem exposure_expected_gap [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ) :
    |∫ ω, (popRisk P ℓ (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T))
        ∂(coupled Q P N)|
      ≤ 2 * A * α * G * (∑ k ∈ range T,
          responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) / N := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  set traj : Θ → (Fin N → 𝒵) → ℕ → E := fun θ S => psgd W grad α (w₀ θ) (sched θ) S with htraj
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hG0 : 0 ≤ G := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨z⟩ : Nonempty 𝒵 := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    exact (norm_nonneg _).trans (hG z w hw)
  have hmemW : ∀ θ S t, traj θ S t ∈ W := fun θ S t => psgd_mem hne hcl hcv (hw₀ θ) _ S t
  have hK : ∀ θ S, ema β (traj θ S) T ∈ W := fun θ S =>
    ema_mem_of_convex hβ0.le hβ1.le hcv fun t _ => hmemW θ S t
  have hmT : Measurable fun p : Θ × (Fin N → 𝒵) => ema β (traj p.1 p.2) T := by
    simp_rw [ema_eq_weighted]
    exact Finset.measurable_sum _ fun t _ =>
      (measurable_psgd hne hcl hcv hgradm α hw₀m hsched t).const_smul _
  have hbd : ∀ z, ∀ w ∈ W, ‖ℓ w z‖ ≤ B := fun z w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓB z w hw).1]; exact (hℓB z w hw).2
  have hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P) :=
    Integrable.of_bound (hℓm.comp ((hmT.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun p => hbd _ _ (hK _ _))
  have hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)) := fun i =>
    Integrable.of_bound (hℓm.comp (hmT.prodMk ((measurable_pi_apply i).comp
      measurable_snd))).aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hbd _ _ (hK _ _))
  -- exposure bound, pathwise
  set C : ℝ := 2 * α * G / b * ∑ s ∈ range T, responseKernel β r (T - 1 - s) * b with hC
  have hh : ∀ k, 0 ≤ responseKernel β r k := responseKernel_nonneg hβ0.le hβ1.le (Real.sqrt_nonneg _)
  have hexp : ∀ i (ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))),
      ‖ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) T‖
        ≤ 2 * α * G / b * ∑ s ∈ range T, responseKernel β r (T - 1 - s)
            * drawCount (sched ω.1 s) i := by
    intro i ω
    rw [ema_sub]
    have h := psgd_exposure hne hcl hcv hb hα hβ0 hβ1 hG hLipg hmono (hw₀ ω.1) (sched ω.1) ω.2.1 i
      (ω.2.2 i) T
    exact h.1.trans h.2
  have hexpC : ∀ i ω, ‖ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) T‖ ≤ C := by
    intro i ω
    refine (hexp i ω).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (drawCount_le _ _) (hh _)) (by positivity))
  have hrep : ∀ i : Fin N, Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      (ω.1, replaced i ω) := fun i =>
    measurable_fst.prodMk (measurable_update'.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have hdI : ∀ i : Fin N, Integrable (fun ω => A * ‖ema β (fun s => traj ω.1 ω.2.1 s
      - traj ω.1 (replaced i ω) s) T‖) (coupled Q P N) := by
    intro i
    have hm : Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
        ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) T := by
      simp_rw [ema_sub]
      exact (hmT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        (hmT.comp (hrep i))
    refine Integrable.of_bound (hm.norm.const_mul A).aestronglyMeasurable (A * C)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexpC i ω) hA
  have hgap := abs_gap_le_sum Q P β traj ℓ T W hK hLip hF hFi hdI
  refine hgap.trans ?_
  rw [← integral_finsetSum _ fun i _ => hdI i]
  have hpt : ∀ ω, ∑ i, A * ‖ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) T‖
      ≤ A * (2 * α * G * ∑ k ∈ range T, responseKernel β r k) := by
    intro ω
    rw [← mul_sum, ← sum_exposure (sched ω.1) hb (responseKernel β r) T α G]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hexp i ω) hA
  have hint := integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      sum_nonneg fun i _ => mul_nonneg hA (norm_nonneg _)) (integrable_const
      (A * (2 * α * G * ∑ k ∈ range T, responseKernel β r k)) (μ := coupled Q P N))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const, probReal_univ, one_smul] at hint
  calc (N : ℝ)⁻¹ * ∫ ω, ∑ i, A * ‖ema β (fun s => traj ω.1 ω.2.1 s
        - traj ω.1 (replaced i ω) s) T‖ ∂(coupled Q P N)
      ≤ (N : ℝ)⁻¹ * (A * (2 * α * G * ∑ k ∈ range T, responseKernel β r k)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hN.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

end

end EMA
