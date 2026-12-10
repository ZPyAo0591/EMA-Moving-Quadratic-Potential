/-
`thm:high_probability_memory` (appendix E, "Conditional generalization from exposure").

The statement is conditional on a fixed, data-independent training seed `ω`. At that seed, the
trained EMA parameter is a deterministic function `alg : 𝒵^N → W` of the dataset
(`alg S = w̃_T`, `alg (update S i z) = w̃_{T,i}`), and the dataset is `S ∼ P^N` (`Measure.pi`).
`W` is any pseudo-metric space (paper: `ℝ^d` with the Euclidean distance).

Hypotheses, as in the paper:
* stability: `dist (alg S) (alg S') ≤ x_i` for all neighbouring `S, S' = update S i z`,
  with deterministic `x_i ≥ 0`;
* `0 ≤ ℓ(w; z) ≤ B` for all `w, z`;
* `ℓ(·; z)` is `A`-Lipschitz (`A ≥ 0`) on a parameter set `K` containing every output `alg S`;
* measurability of `(S, z) ↦ ℓ(alg S; z)` (needed for the events and expectations to make sense).

* `genGap_boundedDiff` : neighbouring datasets change the gap by at most `2A x_i + B/N`.
* `abs_integral_genGap_le` : `|E gap| ≤ (A/N) ‖x‖₁`, via `lem:replace_one`.
* `high_probability_memory` : `eq:high_probability_generalization` with probability `≥ 1 - δ`.
-/
import EMA.Generalization.ReplaceOne
import EMA.Auxiliary.BoundedDifferences

namespace EMA

open MeasureTheory ProbabilityTheory Real Finset

noncomputable section

variable {𝒵 W : Type*} [MeasurableSpace 𝒵] [PseudoMetricSpace W] {N : ℕ}

/-- Generalization gap `𝓛_P(alg S) - 𝓛_S(alg S)`. -/
def genGap (P : Measure 𝒵) (ℓ : W → 𝒵 → ℝ) (alg : (Fin N → 𝒵) → W) (S : Fin N → 𝒵) : ℝ :=
  popRisk P ℓ (alg S) - empRisk ℓ S (alg S)

lemma measurable_genGap (P : Measure 𝒵) [IsProbabilityMeasure P] (ℓ : W → 𝒵 → ℝ)
    (alg : (Fin N → 𝒵) → W) (hmeas : Measurable fun p : (Fin N → 𝒵) × 𝒵 => ℓ (alg p.1) p.2) :
    Measurable (genGap P ℓ alg) := by
  have h1 : Measurable fun S : Fin N → 𝒵 => popRisk P ℓ (alg S) :=
    (hmeas.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have h2 : Measurable fun S : Fin N → 𝒵 => empRisk ℓ S (alg S) := by
    unfold empRisk
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))
  exact h1.sub h2

/-- Neighbouring datasets change the generalization gap by at most `2A x_i + B/N`. -/
theorem genGap_boundedDiff [NeZero N] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (ℓ : W → 𝒵 → ℝ) (alg : (Fin N → 𝒵) → W) (K : Set W) (hK : ∀ S, alg S ∈ K) {A B : ℝ}
    (hA : 0 ≤ A) (hℓ0 : ∀ w z, 0 ≤ ℓ w z) (hℓB : ∀ w z, ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ w' ∈ K, |ℓ w z - ℓ w' z| ≤ A * dist w w')
    (x : Fin N → ℝ) (hstab : ∀ S i z, dist (alg S) (alg (Function.update S i z)) ≤ x i)
    (hmeas : Measurable fun p : (Fin N → 𝒵) × 𝒵 => ℓ (alg p.1) p.2) :
    BoundedDiff (genGap P ℓ alg) (fun i => 2 * A * x i + B / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  intro S i z
  set S' := Function.update S i z
  have hd : A * dist (alg S) (alg S') ≤ A * x i := mul_le_mul_of_nonneg_left (hstab S i z) hA
  have hlip : ∀ y, |ℓ (alg S) y - ℓ (alg S') y| ≤ A * x i := fun y =>
    (hLip y _ (hK S) _ (hK S')).trans hd
  have hint : ∀ T : Fin N → 𝒵, Integrable (fun y => ℓ (alg T) y) P := by
    intro T
    refine Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓ0 _ _)]
    exact hℓB _ _
  -- population part
  have hpop : |popRisk P ℓ (alg S) - popRisk P ℓ (alg S')| ≤ A * x i := by
    unfold popRisk
    rw [← integral_sub (hint S) (hint S')]
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun y => ℓ (alg S) y - ℓ (alg S') y) (C := A * x i)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hlip y)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  -- empirical part, first the parameter change
  have hemp1 : |empRisk ℓ S (alg S) - empRisk ℓ S (alg S')| ≤ A * x i := by
    unfold empRisk
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hN]
    calc (N : ℝ)⁻¹ * |∑ k, (ℓ (alg S) (S k) - ℓ (alg S') (S k))|
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, A * x i := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hlip (S k))
      _ = A * x i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  -- then the sample change
  have hemp2 : |empRisk ℓ S (alg S') - empRisk ℓ S' (alg S')| ≤ B / N := by
    unfold empRisk
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [S', Function.update_self]
      rw [abs_mul, abs_inv, abs_of_pos hN, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hN.le
      rw [abs_le]
      constructor <;> linarith [hℓ0 (alg S') (S i), hℓB (alg S') (S i), hℓ0 (alg S') z,
        hℓB (alg S') z]
    · intro k _ hk
      simp [S', Function.update_of_ne hk]
    · simp
  unfold genGap
  calc |popRisk P ℓ (alg S) - empRisk ℓ S (alg S) - (popRisk P ℓ (alg S') - empRisk ℓ S' (alg S'))|
      = |(popRisk P ℓ (alg S) - popRisk P ℓ (alg S'))
          - ((empRisk ℓ S (alg S) - empRisk ℓ S (alg S'))
            + (empRisk ℓ S (alg S') - empRisk ℓ S' (alg S')))| := by ring_nf
    _ ≤ |popRisk P ℓ (alg S) - popRisk P ℓ (alg S')|
          + (|empRisk ℓ S (alg S) - empRisk ℓ S (alg S')|
            + |empRisk ℓ S (alg S') - empRisk ℓ S' (alg S')|) :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ A * x i + (A * x i + B / N) := by gcongr
    _ = 2 * A * x i + B / N := by ring

/-- Mean of the generalization gap, through `lem:replace_one`: `|E gap| ≤ (A/N) ∑_i |x_i|`. -/
theorem abs_integral_genGap_le [NeZero N] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (ℓ : W → 𝒵 → ℝ) (alg : (Fin N → 𝒵) → W) (K : Set W) (hK : ∀ S, alg S ∈ K) {A B : ℝ}
    (hA : 0 ≤ A) (hℓ0 : ∀ w z, 0 ≤ ℓ w z) (hℓB : ∀ w z, ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ w' ∈ K, |ℓ w z - ℓ w' z| ≤ A * dist w w')
    (x : Fin N → ℝ) (hstab : ∀ S i z, dist (alg S) (alg (Function.update S i z)) ≤ x i)
    (hmeas : Measurable fun p : (Fin N → 𝒵) × 𝒵 => ℓ (alg p.1) p.2) :
    |∫ S, genGap P ℓ alg S ∂(Measure.pi fun _ : Fin N => P)| ≤ A / N * ∑ i, |x i| := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set μS := Measure.pi fun _ : Fin N => P
  set Q : Measure Unit := Measure.dirac ()
  have hbd : ∀ w z, ‖ℓ w z‖ ≤ B := fun w z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓ0 w z)]
    exact hℓB w z
  have hF : Integrable (fun p : (Unit × (Fin N → 𝒵)) × 𝒵 => ℓ (alg p.1.2) p.2)
      ((Q.prod μS).prod P) :=
    Integrable.of_bound (hmeas.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ => hbd _ _)
  have hFi : ∀ i : Fin N, Integrable (fun p : Unit × (Fin N → 𝒵) => ℓ (alg p.2) (p.2 i))
      (Q.prod μS) := fun i =>
    Integrable.of_bound (hmeas.comp (measurable_snd.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ => hbd _ _)
  have hro := replace_one (N := N) Q P (fun _ S => alg S) ℓ hF hFi
  have hproj : MeasurePreserving (fun ω : Unit × ((Fin N → 𝒵) × (Fin N → 𝒵)) => ω.2.1)
      (Q.prod (μS.prod μS)) μS := measurePreserving_fst.comp measurePreserving_snd
  have hL : ∫ ω, (popRisk P ℓ (alg ω.2.1) - empRisk ℓ ω.2.1 (alg ω.2.1)) ∂(Q.prod (μS.prod μS))
      = ∫ S, genGap P ℓ alg S ∂μS :=
    integral_comp_mp hproj (measurable_genGap P ℓ alg hmeas).aestronglyMeasurable
  rw [← hL, hro, abs_mul, abs_inv, abs_of_pos hN]
  have hterm : ∀ i : Fin N, |∫ ω, (ℓ (alg (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i)
      - ℓ (alg ω.2.1) (ω.2.1 i)) ∂(Q.prod (μS.prod μS))| ≤ A * |x i| := by
    intro i
    have := norm_integral_le_of_norm_le_const (μ := Q.prod (μS.prod μS))
      (f := fun ω : Unit × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
        ℓ (alg (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i) - ℓ (alg ω.2.1) (ω.2.1 i))
      (C := A * |x i|) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        refine (hLip _ _ (hK _) _ (hK _)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hA
        rw [dist_comm]
        exact (hstab _ i _).trans (le_abs_self _))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  calc (N : ℝ)⁻¹ * |∑ i, ∫ ω, (ℓ (alg (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i)
        - ℓ (alg ω.2.1) (ω.2.1 i)) ∂(Q.prod (μS.prod μS))|
      ≤ (N : ℝ)⁻¹ * ∑ i, A * |x i| := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    _ = A / N * ∑ i, |x i| := by rw [← Finset.mul_sum]; ring

/-- `thm:high_probability_memory` (`eq:high_probability_generalization`), conditional on a fixed
data-independent seed: for `0 < δ < 1` and `N ≥ 1`, with probability at least `1 - δ` over
`S ∼ P^N`,
`|𝓛_P(w̃_T) - 𝓛_S(w̃_T)| ≤ (A/N)‖x‖₁ + √(½ log(2/δ)) ‖2A x + (B/N) 𝟙‖`
(`‖·‖₁` = `∑ |x_i|`, `‖·‖` the Euclidean norm on `ℝ^N`). -/
theorem high_probability_memory [NeZero N] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (ℓ : W → 𝒵 → ℝ) (alg : (Fin N → 𝒵) → W) (K : Set W) (hK : ∀ S, alg S ∈ K) {A B : ℝ}
    (hA : 0 ≤ A) (hℓ0 : ∀ w z, 0 ≤ ℓ w z) (hℓB : ∀ w z, ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ w' ∈ K, |ℓ w z - ℓ w' z| ≤ A * dist w w')
    (x : Fin N → ℝ) (_hx : ∀ i, 0 ≤ x i)
    (hstab : ∀ S i z, dist (alg S) (alg (Function.update S i z)) ≤ x i)
    (hmeas : Measurable fun p : (Fin N → 𝒵) × 𝒵 => ℓ (alg p.1) p.2) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N => P).real {S | |popRisk P ℓ (alg S) - empRisk ℓ S (alg S)|
      ≤ A / N * ∑ i, |x i| + √(1 / 2 * Real.log (2 / δ))
          * ‖(WithLp.toLp 2 (fun i => 2 * A * x i + B / N) : EuclideanSpace ℝ (Fin N))‖} := by
  set μS := Measure.pi fun _ : Fin N => P
  set g := genGap P ℓ alg with hgdef
  set c : Fin N → ℝ := fun i => 2 * A * x i + B / N with hcdef
  set M := ∑ i, c i ^ 2 with hMdef
  have hnorm : ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin N))‖ = √M := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, hMdef]
  have hgm : Measurable g := measurable_genGap P ℓ alg hmeas
  have hbd := genGap_boundedDiff P ℓ alg K hK hA hℓ0 hℓB hLip x hstab hmeas
  have hmean := abs_integral_genGap_le P ℓ alg K hK hA hℓ0 hℓB hLip x hstab hmeas
  set E := ∫ S, g S ∂μS
  set L := A / N * ∑ i, |x i|
  set bound := L + √(1 / 2 * Real.log (2 / δ)) * √M with hbdef
  change 1 - δ ≤ μS.real {S | |g S| ≤ L + √(1 / 2 * Real.log (2 / δ)) * ‖(WithLp.toLp 2 c :
    EuclideanSpace ℝ (Fin N))‖}
  rw [hnorm]
  have hMD := bounded_differences_pi (fun _ : Fin N => P) hgm hbd
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ => sq_nonneg (c i) : 0 ≤ M) with hM | hM
  · -- zero sensitivity mass: the gap equals its mean
    have hc0 : ∀ i, c i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 hM.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hconst := hMD.2 hc0
    have huniv : {S | |g S| ≤ L + √(1 / 2 * Real.log (2 / δ)) * √M} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have : g S = E := by linarith [hconst S]
      rw [this]
      exact hmean.trans (le_add_of_nonneg_right (by positivity))
    rw [huniv, probReal_univ]
    linarith
  · -- McDiarmid with `u = √(½ log(2/δ)) √M`
    set u := √(1 / 2 * Real.log (2 / δ)) * √M with hudef
    have hu : 0 < u := by positivity
    have htail := hMD.1 u hu
    have hM' : M ≠ 0 := hM.ne'
    have hexp : -2 * u ^ 2 / M = -Real.log (2 / δ) := by
      rw [hudef, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM.le]
      field_simp
      ring
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div] at htail
    have htail' : μS.real {S | u ≤ |g S - E|} ≤ δ := by
      refine htail.trans (le_of_eq ?_)
      field_simp
    have hsub : {S | bound < |g S|} ⊆ {S | u ≤ |g S - E|} := by
      intro S hS
      simp only [Set.mem_ofPred_eq] at hS ⊢
      have h1 : |g S| ≤ |E| + |g S - E| := by
        calc |g S| = |E + (g S - E)| := by ring_nf
          _ ≤ |E| + |g S - E| := abs_add_le _ _
      rw [hbdef] at hS
      linarith
    have hcompl : {S | |g S| ≤ bound} = {S | bound < |g S|}ᶜ := by
      ext S; simp [not_lt]
    have hmeasS : MeasurableSet {S | bound < |g S|} :=
      measurableSet_lt measurable_const hgm.abs
    rw [← hbdef, hcompl, probReal_compl_eq_one_sub hmeasS]
    linarith [measureReal_mono (μ := μS) hsub]

end

end EMA
