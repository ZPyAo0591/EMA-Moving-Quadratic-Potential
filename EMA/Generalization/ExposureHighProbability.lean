/-
`thm:independent_exposure_bound`, high-probability clauses, CONDITIONAL on step (a) of the paper's
proof.

Step (a) of the proof invokes Corollary 6 of `nguyencung2026algorithmic`, recorded here as the
explicit hypothesis
`StabilityConcentration P N`: the corollary exactly as it is used in step (a), for every
`[0,B]`-valued loss functional of the dataset with coordinatewise uniform stability constants
`ε_i`. Everything else in the proof is formalized:

* `exposure_balance` : `eq:exposure_balance`, `‖x‖² = ‖x - (∑a/N)𝟙‖² + (∑a)²/N`.
* `exposure_joint_bound_of_concentration` : `eq:exposure_joint_bound` (conditional on step (a)),
  with the schedule event of `thm:exposure_concentration` and the union bound over the data and
  schedule events.
* `explicit_minibatch_rate_of_concentration` : `eq:explicit_minibatch_generalization` and
  `eq:explicit_minibatch_rate` for projected minibatch SGD with independent uniform sampling with
  replacement (conditional on step (a)), including `1 - r ≥ αλ/2` and
  `eq:minibatch_exposure_scale` (`minibatch_rate_le`).

For the separate formalization of `StabilityConcentration P N` and unconditional instantiation,
see `External/NguyenCung2026/Corollary6.lean`.
-/
import EMA.Generalization.ExposureConcentration
import EMA.Generalization.ExposureExpectation
import EMA.Generalization.SignedGapFirst

namespace EMA

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

noncomputable section

/-- `p_δ = log(e²/δ)`. -/
def pDelta (δ : ℝ) : ℝ := Real.log (Real.exp 2 / δ)

/-- `c_η = √(1 - 1/N) + √(log(1/η))`. -/
def cEta (N : ℕ) (η : ℝ) : ℝ := √(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))

lemma pDelta_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ pDelta δ := by
  unfold pDelta
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ hδ0, one_mul]
  have := Real.add_one_le_exp 2
  linarith

lemma cEta_nonneg (N : ℕ) (η : ℝ) : 0 ≤ cEta N η := by unfold cEta; positivity

/-- Step (a) of the proof of `thm:independent_exposure_bound`, i.e. Corollary 6 of
`nguyencung2026algorithmic` exactly as the paper uses it (NOT proved here; an explicit hypothesis):
for every jointly measurable `F(S, z) ∈ [0, B]` whose coordinatewise uniform stability constants
are `ε_i` (`|F(S,z) - F(S',z)| ≤ ε_i` whenever `S, S'` differ only in coordinate `i`) and every
`δ ∈ (0,1)`, with `P^N`-probability at least `1 - δ`,
`|∫ F(S,z) dP(z) - N⁻¹ ∑_j F(S, S_j)| ≤ 84 p_δ (N⁻¹ ∑_i ε_i²)^{1/2} + B √(p_δ/N) + 2B p_δ/N`. -/
def StabilityConcentration {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Measure 𝒵) (N : ℕ) : Prop :=
  ∀ (F : (Fin N → 𝒵) → 𝒵 → ℝ) (B : ℝ) (ε : Fin N → ℝ) (δ : ℝ),
    Measurable (Function.uncurry F) →
    (∀ S z, 0 ≤ F S z ∧ F S z ≤ B) →
    (∀ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ∀ z, |F S z - F S' z| ≤ ε i) →
    0 < δ → δ < 1 →
    (Measure.pi fun _ : Fin N => P).real
      {S | 84 * pDelta δ * √((N : ℝ)⁻¹ * ∑ i, ε i ^ 2) + B * √(pDelta δ / N)
          + 2 * B * pDelta δ / N
        < |(∫ z, F S z ∂P) - (N : ℝ)⁻¹ * ∑ j, F S (S j)|} ≤ δ

variable {n N : ℕ}

lemma exposureVec_apply (a : Fin n → ℝ) (y : Fin n → Fin N) (k : Fin N) :
    exposureVec a y k = ∑ s, a s * if y s = k then 1 else 0 := by
  simp [exposureVec]

/-- `∑_i x_i = ∑_s a_s`: every draw selects exactly one index. -/
lemma sum_exposureVec (a : Fin n → ℝ) (y : Fin n → Fin N) :
    ∑ k, exposureVec a y k = ∑ s, a s := by
  simp_rw [exposureVec_apply]
  rw [Finset.sum_comm]
  simp [mul_ite]

/-- `eq:exposure_balance`: `‖x‖² = ‖x - (∑a/N)𝟙‖² + (∑a)²/N`. -/
theorem exposure_balance [NeZero N] (a : Fin n → ℝ) (y : Fin n → Fin N) :
    ‖exposureVec a y‖ ^ 2 = expoDev a y ^ 2 + (∑ s, a s) ^ 2 / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hsum := sum_exposureVec a y
  rw [expoDev, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  set m := (∑ s, a s) / N with hm
  have hc : ∀ k, ‖(exposureVec a y - m • onesVec N) k‖ ^ 2 = (exposureVec a y k - m) ^ 2 := by
    intro k
    simp [onesVec, Real.norm_eq_abs, sq_abs]
  simp_rw [hc, Real.norm_eq_abs, sq_abs]
  have e : ∀ k, exposureVec a y k ^ 2
      = (exposureVec a y k - m) ^ 2 + (2 * m * exposureVec a y k - m ^ 2) := fun k => by ring
  calc ∑ k, exposureVec a y k ^ 2
      = ∑ k, ((exposureVec a y k - m) ^ 2 + (2 * m * exposureVec a y k - m ^ 2)) :=
        Finset.sum_congr rfl fun k _ => e k
    _ = ∑ k, (exposureVec a y k - m) ^ 2 + (2 * m * ∑ k, exposureVec a y k - N * m ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
        congr 1
        rw [hsum, hm]
        field_simp
        ring

/-- `N⁻¹ ∑_i (A x_i)² ≤ A² [(∑a)²/N² + c_η²/N ∑ a²]` on the schedule event of
`eq:exposure_concentration`. -/
lemma rms_exposure_le [NeZero N] (a : Fin n → ℝ) (y : Fin n → Fin N) {A c : ℝ}
    (hdev : expoDev a y ≤ c * √(∑ s, a s ^ 2)) :
    √((N : ℝ)⁻¹ * ∑ i, (A * exposureVec a y i) ^ 2)
      ≤ |A| * √((∑ s, a s) ^ 2 / N ^ 2 + c ^ 2 / N * ∑ s, a s ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hS : 0 ≤ ∑ s, a s ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hnorm : ∑ i, (A * exposureVec a y i) ^ 2 = A ^ 2 * ‖exposureVec a y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
  have hdev2 : expoDev a y ^ 2 ≤ c ^ 2 * ∑ s, a s ^ 2 := by
    have h0 : 0 ≤ expoDev a y := norm_nonneg _
    calc expoDev a y ^ 2 ≤ (c * √(∑ s, a s ^ 2)) ^ 2 := pow_le_pow_left₀ h0 hdev 2
      _ = c ^ 2 * ∑ s, a s ^ 2 := by rw [mul_pow, Real.sq_sqrt hS]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have key : (N : ℝ)⁻¹ * (expoDev a y ^ 2 + (∑ s, a s) ^ 2 / N)
      ≤ (∑ s, a s) ^ 2 / N ^ 2 + c ^ 2 / N * ∑ s, a s ^ 2 := by
    have h1 : (N : ℝ)⁻¹ * expoDev a y ^ 2 ≤ c ^ 2 / N * ∑ s, a s ^ 2 := by
      rw [div_eq_mul_inv, mul_comm (c ^ 2) _, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdev2 (inv_nonneg.mpr hN.le)
    have h2 : (N : ℝ)⁻¹ * ((∑ s, a s) ^ 2 / N) = (∑ s, a s) ^ 2 / N ^ 2 := by
      field_simp
    rw [mul_add, h2]
    linarith
  calc (N : ℝ)⁻¹ * ∑ i, (A * exposureVec a y i) ^ 2
      = A ^ 2 * ((N : ℝ)⁻¹ * (expoDev a y ^ 2 + (∑ s, a s) ^ 2 / N)) := by
        rw [hnorm, exposure_balance]; ring
    _ ≤ A ^ 2 * ((∑ s, a s) ^ 2 / N ^ 2 + c ^ 2 / N * ∑ s, a s ^ 2) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg A)

/-- Union bound in the form used for "with probability at least `1 - δ - η`". -/
lemma one_sub_le_measureReal_of_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (h : μ sᶜ ≤ ENNReal.ofReal δ + ENNReal.ofReal η) : 1 - δ - η ≤ μ.real s := by
  have h1 : (1 : ENNReal) ≤ μ s + μ sᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self s]
    exact measure_union_le _ _
  have h2 : μ s = ENNReal.ofReal (μ.real s) := (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm
  have h3 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (μ.real s + δ + η) := by
    rw [ENNReal.ofReal_add (by positivity) hη, ENNReal.ofReal_add measureReal_nonneg hδ,
      ENNReal.ofReal_one, ← h2, add_assoc]
    exact h1.trans (by gcongr)
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  linarith

/-- `.real ≤ δ` as an `ENNReal` bound. -/
lemma measure_le_ofReal_of_real_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} {δ : ℝ} (h : μ.real s ≤ δ) : μ s ≤ ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]
  exact ENNReal.ofReal_le_ofReal h

/-- **`thm:independent_exposure_bound`, `eq:exposure_joint_bound`, CONDITIONAL on step (a)**
(`hcor : StabilityConcentration P N`, Corollary 6 of `nguyencung2026algorithmic` as used in the
proof; not proved here).

Setting, literally the theorem's: a data-independent seed `θ ∼ Q` fixes the training algorithm,
in particular the schedule `J θ = (J_0, …, J_{n-1})` of independent uniform indices
(`Q.map J = Unif(Fin N)^n`), and the dataset `S ∼ P^N` is independent of `θ` (product space
`Q ⊗ P^N`). The output `out θ S` (the EMA iterate `w̃_T`) is jointly measurable and lies in a set
`K` on which `0 ≤ ℓ(·;z) ≤ B` and `ℓ(·;z)` is `A`-Lipschitz (the "relevant domain"); `ℓ` is jointly
measurable. Exposure: `x_i = ∑_s a_s 1{J_s = i}` with deterministic `a_s ≥ 0`, and
`‖w̃_T(S) - w̃_T(S')‖ ≤ x_i` for all neighbouring datasets `S, S'` differing at `i`, at each seed.
Conclusion, for `δ, η ∈ (0,1)`: with probability at least `1 - δ - η` over the data and schedule,
`|𝓛_P(w̃_T) - 𝓛_S(w̃_T)| ≤ 84 A p_δ [(∑a)²/N² + c_η²/N ∑a²]^{1/2} + B √(p_δ/N) + 2B p_δ/N`. -/
theorem exposure_joint_bound_of_concentration [NeZero N] {Θ 𝒵 E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒵] [NormedAddCommGroup E] [MeasurableSpace E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (hcor : StabilityConcentration P N)
    (out : Θ → (Fin N → 𝒵) → E) (hout : Measurable (Function.uncurry out))
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable (Function.uncurry ℓ)) {K : Set E}
    (hK : ∀ θ S, out θ S ∈ K) {A B : ℝ} (hA : 0 ≤ A)
    (hℓB : ∀ z, ∀ w ∈ K, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ v ∈ K, |ℓ w z - ℓ v z| ≤ A * ‖w - v‖)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) (J : Θ → Fin n → Fin N) (hJm : Measurable J)
    (hJ : Q.map J = unifPi n N)
    (hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ exposureVec a (J θ) i)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (out p.1 p.2) - empRisk ℓ p.2 (out p.1 p.2)|
        ≤ 84 * A * pDelta δ * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} := by
  have hp := pDelta_nonneg hδ0 hδ1
  set Pn := Measure.pi fun _ : Fin N => P with hPn
  set μ := Q.prod Pn with hμ
  set gap : Θ × (Fin N → 𝒵) → ℝ :=
    fun q => popRisk P ℓ (out q.1 q.2) - empRisk ℓ q.2 (out q.1 q.2) with hgap
  set ε : Θ → Fin N → ℝ := fun θ i => A * exposureVec a (J θ) i with hε
  set b1 : Θ → ℝ := fun θ => 84 * pDelta δ * √((N : ℝ)⁻¹ * ∑ i, ε θ i ^ 2)
    + B * √(pDelta δ / N) + 2 * B * pDelta δ / N with hb1
  set fin : ℝ := 84 * A * pDelta δ * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2)
    + B * √(pDelta δ / N) + 2 * B * pDelta δ / N with hfin
  -- measurability of the gap and of the data-event bound
  have hgapm : Measurable gap := by
    have hf : Measurable fun q : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (out q.1.1 q.1.2) q.2 :=
      hℓm.comp ((hout.comp measurable_fst).prodMk measurable_snd)
    have h1 : Measurable fun q : Θ × (Fin N → 𝒵) => popRisk P ℓ (out q.1 q.2) :=
      (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have h2 : Measurable fun q : Θ × (Fin N → 𝒵) => empRisk ℓ q.2 (out q.1 q.2) := by
      unfold empRisk
      refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _
      exact hℓm.comp (hout.prodMk ((measurable_pi_apply j).comp measurable_snd))
    exact h1.sub h2
  have hxm : ∀ i, Measurable fun θ => exposureVec a (J θ) i := fun i =>
    (Measurable.of_discrete (f := fun y : Fin n → Fin N => exposureVec a y i)).comp hJm
  have hb1m : Measurable b1 := by
    have : Measurable fun θ => ∑ i, ε θ i ^ 2 :=
      Finset.measurable_sum _ fun i _ => ((hxm i).const_mul A).pow_const 2
    exact (((this.const_mul _).sqrt.const_mul _).add_const _).add_const _
  set bad1 : Set (Θ × (Fin N → 𝒵)) := {q | b1 q.1 < |gap q|} with hbad1
  have hbad1m : MeasurableSet bad1 :=
    measurableSet_lt (hb1m.comp measurable_fst) (continuous_abs.measurable.comp hgapm)
  -- data event: step (a) for every seed, integrated over the seed
  have hμbad1 : μ bad1 ≤ ENNReal.ofReal δ := by
    rw [hμ, Measure.prod_apply hbad1m]
    calc ∫⁻ θ, Pn (Prod.mk θ ⁻¹' bad1) ∂Q ≤ ∫⁻ _θ, ENNReal.ofReal δ ∂Q := by
          refine lintegral_mono fun θ => ?_
          refine measure_le_ofReal_of_real_le ?_
          have hF : Measurable (Function.uncurry fun (S : Fin N → 𝒵) (z : 𝒵) => ℓ (out θ S) z) :=
            hℓm.comp ((hout.comp (measurable_prodMk_left.comp measurable_fst)).prodMk
              measurable_snd)
          have hFB : ∀ S z, 0 ≤ ℓ (out θ S) z ∧ ℓ (out θ S) z ≤ B := fun S z =>
            hℓB z _ (hK θ S)
          have hFs : ∀ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
              ∀ z, |ℓ (out θ S) z - ℓ (out θ S') z| ≤ ε θ i := fun i S S' hSS' z =>
            (hLip z _ (hK θ S) _ (hK θ S')).trans
              (mul_le_mul_of_nonneg_left (hstab θ i S S' hSS') hA)
          exact (measureReal_mono (fun S hS => hS)).trans
            (hcor _ B (ε θ) δ hF hFB hFs hδ0 hδ1)
      _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]
  -- schedule event: `thm:exposure_concentration`
  set good2 : Set Θ := {θ | expoDev a (J θ) ≤ cEta N η * √(∑ s, a s ^ 2)} with hgood2
  have hQ2 : Q good2ᶜ ≤ ENNReal.ofReal η := by
    have hset : good2ᶜ = J ⁻¹' {y | cEta N η * √(∑ s, a s ^ 2) < expoDev a y} := by
      ext θ; simp [good2, not_le]
    rw [hset, ← Measure.map_apply hJm (Set.toFinite _).measurableSet, hJ]
    exact measure_le_ofReal_of_real_le (exposure_concentration_pi a ha hη0 hη1).1
  -- on the schedule event the data-event bound is at most the final bound
  have hsub : {q : Θ × (Fin N → 𝒵) | |gap q| ≤ fin}ᶜ ⊆ bad1 ∪ (good2ᶜ ×ˢ Set.univ) := by
    intro q hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hq
    by_cases h2 : q.1 ∈ good2
    · left
      show b1 q.1 < |gap q|
      refine lt_of_le_of_lt ?_ hq
      have hr := rms_exposure_le (A := A) a (J q.1) h2
      rw [abs_of_nonneg hA] at hr
      have h84 : 84 * pDelta δ * √((N : ℝ)⁻¹ * ∑ i, ε q.1 i ^ 2)
          ≤ 84 * A * pDelta δ
            * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2) := by
        calc 84 * pDelta δ * √((N : ℝ)⁻¹ * ∑ i, ε q.1 i ^ 2)
            ≤ 84 * pDelta δ * (A * √((∑ s, a s) ^ 2 / N ^ 2
                + cEta N η ^ 2 / N * ∑ s, a s ^ 2)) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = _ := by ring
      simp only [hb1, hfin]
      linarith
    · right
      exact ⟨h2, Set.mem_univ _⟩
  have hfinal : μ {q | |gap q| ≤ fin}ᶜ ≤ ENNReal.ofReal δ + ENNReal.ofReal η := by
    calc μ {q | |gap q| ≤ fin}ᶜ ≤ μ (bad1 ∪ (good2ᶜ ×ˢ Set.univ)) := measure_mono hsub
      _ ≤ μ bad1 + μ (good2ᶜ ×ˢ Set.univ) := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal η := by
        refine add_le_add hμbad1 ?_
        rw [hμ, Measure.prod_prod, measure_univ, mul_one]
        exact hQ2
  exact one_sub_le_measureReal_of_compl hδ0.le hη0.le hfinal

/-! ### Minibatch specialization -/

/-- The `T b` draws of the first `T` batches enumerated in batch order: draw `s` is draw
`s mod b` of batch `⌊s/b⌋` (`finProdFinEquiv`). -/
def batchOrder {T b : ℕ} (sched : ℕ → Fin b → Fin N) (s : Fin (T * b)) : Fin N :=
  sched (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

/-- Exposure weights of the minibatch specialization, `a_s = 2αG c_{T-1-⌊s/b⌋}/b`
(with `c = h`, the retained response kernel). -/
def batchWeight {T b : ℕ} (c : ℕ → ℝ) (α G : ℝ) (s : Fin (T * b)) : ℝ :=
  2 * α * G / b * c (T - 1 - (finProdFinEquiv.symm s).1)

lemma exposureVec_batch {T b : ℕ} (c : ℕ → ℝ) (α G : ℝ) (sched : ℕ → Fin b → Fin N)
    (i : Fin N) :
    exposureVec (batchWeight (T := T) c α G) (batchOrder sched) i
      = 2 * α * G / b * ∑ t ∈ range T, c (T - 1 - t) * drawCount (sched t) i := by
  rw [exposureVec_apply]
  calc ∑ s, batchWeight (T := T) c α G s * (if batchOrder sched s = i then 1 else 0)
      = ∑ p : Fin T × Fin b, 2 * α * G / b * c (T - 1 - p.1)
          * (if sched p.1 p.2 = i then 1 else 0) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun s => rfl
    _ = ∑ t : Fin T, ∑ l : Fin b, 2 * α * G / b * c (T - 1 - t)
          * (if sched t l = i then 1 else 0) := Fintype.sum_prod_type _
    _ = ∑ t : Fin T, 2 * α * G / b * (c (T - 1 - t) * drawCount (sched t) i) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [drawCount, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun t => c (T - 1 - t) * drawCount (sched t) i) T]

lemma sum_batchWeight {T b : ℕ} (hb : 0 < b) (c : ℕ → ℝ) (α G : ℝ) :
    ∑ s, batchWeight (T := T) (b := b) c α G s = 2 * α * G * ∑ k ∈ range T, c k := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  calc ∑ s, batchWeight (T := T) (b := b) c α G s
      = ∑ p : Fin T × Fin b, 2 * α * G / b * c (T - 1 - p.1) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun s => rfl
    _ = ∑ t : Fin T, (b : ℝ) * (2 * α * G / b * c (T - 1 - t)) := by
        rw [Fintype.sum_prod_type]
        simp
    _ = 2 * α * G * ∑ t ∈ range T, c (T - 1 - t) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => (b : ℝ) * (2 * α * G / b * c (T - 1 - t))) T,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp
    _ = _ := by rw [Finset.sum_range_reflect c T]

lemma sum_batchWeight_sq {T b : ℕ} (hb : 0 < b) (c : ℕ → ℝ) (α G : ℝ) :
    ∑ s, batchWeight (T := T) (b := b) c α G s ^ 2
      = 4 * α ^ 2 * G ^ 2 / b * ∑ k ∈ range T, c k ^ 2 := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  calc ∑ s, batchWeight (T := T) (b := b) c α G s ^ 2
      = ∑ p : Fin T × Fin b, (2 * α * G / b * c (T - 1 - p.1)) ^ 2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun s => rfl
    _ = ∑ t : Fin T, (b : ℝ) * (2 * α * G / b * c (T - 1 - t)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp
    _ = 4 * α ^ 2 * G ^ 2 / b * ∑ t ∈ range T, c (T - 1 - t) ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun t => (b : ℝ) * (2 * α * G / b * c (T - 1 - t)) ^ 2) T,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp
        ring
    _ = _ := by rw [Finset.sum_range_reflect (fun k => c k ^ 2) T]

/-- `1 - r ≥ αλ/2`, `1 - r² ≥ αλ` and `eq:minibatch_exposure_scale`, assembled into the last
inequality of `eq:explicit_minibatch_generalization`:
`168 A α G p [(∑h)²/N² + c² ∑h²/(N b)]^{1/2} ≤ 336 A G p/λ [1/N² + min{αλ, 1-β}/(N b) c'²]^{1/2}`
for `0 ≤ c ≤ c'`, `r = (1 - 2αλ + α²L²)^{1/2}`, `0 < λ ≤ L`, `0 < α ≤ λ/L²`, `0 < β < 1`. -/
lemma minibatch_rate_le {A G p lam α β L c c' : ℝ} {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hp : 0 ≤ p) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1) (hc0 : 0 ≤ c) (hc : c ≤ c') (T : ℕ) :
    168 * A * α * G * p
        * √((∑ k ∈ range T, responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) ^ 2 / N ^ 2
          + c ^ 2 * (∑ k ∈ range T,
              responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k ^ 2) / (N * b))
      ≤ 336 * A * G * p / lam
        * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * c' ^ 2) := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  set H1 := ∑ k ∈ range T, responseKernel β r k with hH1
  set H2 := ∑ k ∈ range T, responseKernel β r k ^ 2 with hH2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hL : 0 < L := hlam.trans_le hlamL
  have h1 : α * L ^ 2 ≤ lam := by rwa [le_div_iff₀ (by positivity)] at hαL
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := sqrt_contraction_lt_one hlam hlamL hα hαL
  have hrad : 0 ≤ 1 - 2 * α * lam + α ^ 2 * L ^ 2 := by
    have : α ^ 2 * lam ^ 2 ≤ α ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam.le hlamL 2) (sq_nonneg α)
    nlinarith [sq_nonneg (1 - α * lam)]
  have hr2 : r ^ 2 = 1 - 2 * α * lam + α ^ 2 * L ^ 2 := Real.sq_sqrt hrad
  -- `1 - r² ≥ αλ` and `1 - r ≥ αλ/2`
  have h1r2 : α * lam ≤ 1 - r ^ 2 := by
    rw [hr2]; nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]
  have h1r : α * lam / 2 ≤ 1 - r := by nlinarith [sq_nonneg (1 - r)]
  set k := α * lam / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hH1_0 : 0 ≤ H1 := Finset.sum_nonneg fun j _ =>
    responseKernel_nonneg hβ0.le hβ1.le hr0 j
  have hH1_le : H1 ≤ (1 - r)⁻¹ := responseKernel_partial_le hβ0.le hβ1.le hr0 hr1 T
  have hkH1 : k * H1 ≤ 1 := by
    have h1r' : 0 < 1 - r := by linarith
    calc k * H1 ≤ (1 - r) * (1 - r)⁻¹ := mul_le_mul h1r hH1_le hH1_0 h1r'.le
      _ = 1 := mul_inv_cancel₀ h1r'.ne'
  have hH2_0 : 0 ≤ H2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨hm1, -, hm2⟩ := response_mass_upper hβ0 hβ1 hr0 hr1 T
  have hH2a : H2 ≤ 1 / (1 - r ^ 2) := hm1.trans (hm2.trans (min_le_left _ _))
  have hH2b : H2 ≤ (1 - β) / (1 - r) ^ 2 := hm1.trans (hm2.trans (min_le_right _ _))
  have hkH2a : k ^ 2 * H2 ≤ α * lam := by
    have hpos : 0 < 1 - r ^ 2 := by nlinarith
    calc k ^ 2 * H2 ≤ k ^ 2 * (1 / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hH2a (sq_nonneg k)
      _ ≤ α * lam := by
        rw [mul_one_div, div_le_iff₀ hpos, hk]
        have hαl : 0 < α * lam := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1r2 hαl.le]
  have hkH2b : k ^ 2 * H2 ≤ 1 - β := by
    have hpos : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                      positivity
    calc k ^ 2 * H2 ≤ k ^ 2 * ((1 - β) / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left hH2b (sq_nonneg k)
      _ = (1 - β) * (k ^ 2 / (1 - r) ^ 2) := by ring
      _ ≤ (1 - β) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_one hpos]
          exact pow_le_pow_left₀ hk0 h1r 2
      _ = 1 - β := mul_one _
  have hkH2 : k ^ 2 * H2 ≤ min (α * lam) (1 - β) := le_min hkH2a hkH2b
  have hX0 : 0 ≤ H1 ^ 2 / N ^ 2 + c ^ 2 * H2 / (N * b) := by positivity
  calc 168 * A * α * G * p * √(H1 ^ 2 / N ^ 2 + c ^ 2 * H2 / (N * b))
      = 336 * A * G * p / lam * (k * √(H1 ^ 2 / N ^ 2 + c ^ 2 * H2 / (N * b))) := by
        rw [hk]; field_simp; ring
    _ = 336 * A * G * p / lam * √(k ^ 2 * (H1 ^ 2 / N ^ 2 + c ^ 2 * H2 / (N * b))) := by
        rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk0]
    _ ≤ 336 * A * G * p / lam * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * c' ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have e : k ^ 2 * (H1 ^ 2 / N ^ 2 + c ^ 2 * H2 / (N * b))
            = (k * H1) ^ 2 / N ^ 2 + c ^ 2 * (k ^ 2 * H2) / (N * b) := by ring
        rw [e]
        have t1 : (k * H1) ^ 2 / N ^ 2 ≤ 1 / N ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_one₀ (mul_nonneg hk0 hH1_0) hkH1) (by positivity)
        have t2 : c ^ 2 * (k ^ 2 * H2) / (N * b) ≤ min (α * lam) (1 - β) / (N * b) * c' ^ 2 := by
          rw [div_mul_eq_mul_div, mul_comm (min (α * lam) (1 - β))]
          exact div_le_div_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ hc0 hc 2) hkH2 (by positivity) (sq_nonneg _))
            (by positivity)
        linarith

/-- **`thm:independent_exposure_bound`, minibatch specialization, CONDITIONAL on step (a)**
(`hcor`; see `StabilityConcentration`): `eq:explicit_minibatch_generalization` (first conjunct,
"the finite-horizon bound") and `eq:explicit_minibatch_rate` (second conjunct).

Hypotheses (as in the theorem): `W` closed, convex, nonempty in a real Hilbert space; projected
minibatch SGD (`psgd`, metric projection) with a data-independent initialization `w₀ θ ∈ W`,
learning rate `α > 0`, batch size `b ≥ 1`; independent uniform sampling with replacement: the `T b`
draws of the first `T` batches, in batch order, are i.i.d. uniform on `Fin N` under the seed law
(`hunif`; they only need to be independent of the data, which the product space `Q ⊗ P^N`
provides); `‖∇ℓ(w;z)‖ ≤ G`, `∇ℓ(·;z)` `L`-Lipschitz and `λ`-strongly monotone on `W`,
`0 < λ ≤ L`, `0 < α ≤ λ/L²`; `0 ≤ ℓ ≤ B` and `ℓ(·;z)` `A`-Lipschitz on `W`; all maps measurable;
`0 < β < 1`; `r = (1 - 2αλ + α²L²)^{1/2}`; `δ, η ∈ (0,1)`. -/
theorem explicit_minibatch_rate_of_concentration [NeZero N] {Θ 𝒵 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒵] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (hcor : StabilityConcentration P N)
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} {b : ℕ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ)
    (hunif : Q.map (fun θ => batchOrder (T := T) (sched θ)) = unifPi (T * b) N)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 168 * A * α * G * pDelta δ
            * √((∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) ^ 2 / N ^ 2
              + cEta N η ^ 2 * (∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k ^ 2) / (N * b))
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} ∧
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 336 * A * G * pDelta δ / lam
            * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * (1 + √(Real.log (1 / η))) ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  set H1 := ∑ k ∈ range T, responseKernel β r k with hH1
  set H2 := ∑ k ∈ range T, responseKernel β r k ^ 2 with hH2
  set out : Θ → (Fin N → 𝒵) → E := fun θ S => ema β (psgd W grad α (w₀ θ) (sched θ) S) T
    with hout_def
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hp := pDelta_nonneg hδ0 hδ1
  have hG0 : 0 ≤ G := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨z⟩ : Nonempty 𝒵 := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    exact (norm_nonneg _).trans (hG z w hw)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hh : ∀ k, 0 ≤ responseKernel β r k := responseKernel_nonneg hβ0.le hβ1.le hr0
  have hK : ∀ θ S, out θ S ∈ W := fun θ S =>
    ema_mem_of_convex hβ0.le hβ1.le hcv fun t _ => psgd_mem hne hcl hcv (hw₀ θ) _ S t
  have hout : Measurable (Function.uncurry out) := by
    show Measurable fun p : Θ × (Fin N → 𝒵) =>
      ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T
    simp_rw [ema_eq_weighted]
    exact Finset.measurable_sum _ fun t _ =>
      (measurable_psgd hne hcl hcv hgradm α hw₀m hsched t).const_smul _
  set a := batchWeight (T := T) (b := b) (responseKernel β r) α G with ha_def
  have ha : ∀ s, 0 ≤ a s := fun s =>
    mul_nonneg (div_nonneg (by positivity) hbr.le) (hh _)
  have hJm : Measurable fun θ => batchOrder (T := T) (sched θ) :=
    measurable_pi_iff.mpr fun s => hsched _ _
  have hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ exposureVec a (batchOrder (sched θ)) i := by
    intro θ i S S' hSS'
    have hS' : S' = Function.update S i (S' i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, hSS' j hj]
    rw [hS', ha_def, exposureVec_batch]
    have h := psgd_exposure hne hcl hcv hb hα.le hβ0 hβ1 hG hLipg hmono (hw₀ θ) (sched θ) S i
      (S' i) T
    exact h.1.trans h.2
  have hmain := exposure_joint_bound_of_concentration Q P hcor out hout ℓ hℓm hK hA hℓB hLip
    a ha (fun θ => batchOrder (T := T) (sched θ)) hJm hunif hstab hδ0 hδ1 hη0 hη1
  rw [sum_batchWeight hb, sum_batchWeight_sq hb] at hmain
  -- `84 A p [·]^{1/2} = 168 A α G p [·]^{1/2}`
  have hbound : 84 * A * pDelta δ * √((2 * α * G * H1) ^ 2 / N ^ 2
        + cEta N η ^ 2 / N * (4 * α ^ 2 * G ^ 2 / b * H2))
      = 168 * A * α * G * pDelta δ * √(H1 ^ 2 / N ^ 2 + cEta N η ^ 2 * H2 / (N * b)) := by
    have e : (2 * α * G * H1) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * (4 * α ^ 2 * G ^ 2 / b * H2)
        = (2 * α * G) ^ 2 * (H1 ^ 2 / N ^ 2 + cEta N η ^ 2 * H2 / (N * b)) := by
      field_simp; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have h1 : 1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (out p.1 p.2) - empRisk ℓ p.2 (out p.1 p.2)|
        ≤ 168 * A * α * G * pDelta δ * √(H1 ^ 2 / N ^ 2 + cEta N η ^ 2 * H2 / (N * b))
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} := by
    refine hmain.trans (measureReal_mono fun q hq => ?_)
    simp only [Set.mem_ofPred_eq] at hq ⊢
    linarith
  refine ⟨h1, h1.trans (measureReal_mono fun q hq => ?_)⟩
  simp only [Set.mem_ofPred_eq] at hq ⊢
  have hc : cEta N η ≤ 1 + √(Real.log (1 / η)) := by
    unfold cEta
    have : √(1 - 1 / (N : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith
    linarith
  have hle := minibatch_rate_le (A := A) (G := G) (p := pDelta δ) (N := N) hNpos hb hA hG0 hp
    hlam hlamL hα hαL hβ0 hβ1 (cEta_nonneg N η) hc T
  linarith

end

end EMA
