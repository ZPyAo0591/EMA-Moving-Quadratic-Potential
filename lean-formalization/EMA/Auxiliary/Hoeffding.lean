/-
Hoeffding–Efron–Stein calculus on a finite product probability space (input of
`thm:dataset_memory`, appendix D).

Setting: `S = (Z_1, …, Z_N)` with law `P^N = dataLaw P N` on `Fin N → 𝒵`, `P` a probability
measure on an arbitrary measurable space `𝒵`; vector values in a real Hilbert space `E`.

* `pw K z s` : the point whose coordinates in `K` come from `z` and the others from `s`.
* `intOut P K F` : `∏_{i ∈ K} 𝒫_i F`, i.e. `s ↦ ∫ F(pw K z s) dP^N(z)` (integrate out the
  coordinates in `K`, holding the others fixed). `intOut P {i}` is the paper's `𝒫_i`.
* `intOut_intOut` : `𝒫_K 𝒫_L F = 𝒫_{K ∪ L} F` a.e. (the operators commute and are idempotent).
* `integral_inner_intOut_comm` : `E⟪𝒫_K F, H⟫ = E⟪F, 𝒫_K H⟫` (self-adjointness).
* `memLp_intOut` : `𝒫_K` maps `L²` to `L²`.
* `interaction P J F` : `v_J = ∏_{i∈J}(Id - 𝒫_i) ∏_{i∉J} 𝒫_i F`, expanded as
  `∑_{K ⊆ J} (-1)^{|K|} 𝒫_{K ∪ Jᶜ} F` (`eq:interaction_components`).
* `sum_interaction` : `∑_J v_J F = F` (complete decomposition, pointwise).
* `integral_inner_interaction` : `E⟪v_J F, v_{J'} G⟫ = 0` for `J ≠ J'` (orthogonality).
* `integral_inner_intOut_self` : `E⟪F, 𝒫_M F⟫ = ∑_{J ⊆ Mᶜ} E‖v_J F‖²`.
* `integral_inner_replace` : `E⟪F(S^K), G(S^L)⟫ = E⟪F, 𝒫_{K ∆ L} G⟫` on `P^N ⊗ P^N`.
* `integral_norm_jointDiff` : `E‖Δ_I F‖² = 2^{|I|} ∑_{J ⊇ I} E‖v_J F‖²`.
* `interaction_eq_zero_of_dependsOn` : `v_J F = 0` if `F` depends only on coordinates in `A` and
  `J ⊄ A`.
-/
import EMA.Auxiliary.SubsetSums
import EMA.Auxiliary.ConditionalMoments

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}

/-- The data law `P^N` on `Fin N → 𝒵`. -/
abbrev dataLaw (P : Measure 𝒵) (N : ℕ) : Measure (Fin N → 𝒵) := Measure.pi fun _ : Fin N => P

/-- `pw K z s`: coordinates in `K` from `z`, the others from `s` (`S^K = pw K S' S`). -/
def pw (K : Finset (Fin N)) (z s : Fin N → 𝒵) : Fin N → 𝒵 := fun j => if j ∈ K then z j else s j

lemma pw_empty (z s : Fin N → 𝒵) : pw ∅ z s = s := by funext j; simp [pw]

lemma pw_univ (z s : Fin N → 𝒵) : pw univ z s = z := by funext j; simp [pw]

lemma pw_singleton (i : Fin N) (z s : Fin N → 𝒵) : pw {i} z s = Function.update s i (z i) := by
  funext j; by_cases h : j = i
  · subst h; simp [pw]
  · simp [pw, h]

lemma pw_pw (K L : Finset (Fin N)) (z z' s : Fin N → 𝒵) :
    pw L z' (pw K z s) = pw (K ∪ L) (pw L z' z) s := by
  funext j; simp only [pw, mem_union]
  by_cases hL : j ∈ L <;> by_cases hK : j ∈ K <;> simp [hL, hK]

lemma pw_swap_inv (K : Finset (Fin N)) (x y : Fin N → 𝒵) : pw K (pw K x y) (pw K y x) = x := by
  funext j; simp only [pw]; by_cases hK : j ∈ K <;> simp [hK]

lemma pw_symmDiff (K L : Finset (Fin N)) (s s' : Fin N → 𝒵) :
    pw (symmDiff K L) (pw K s s') (pw K s' s) = pw L s' s := by
  funext j; simp only [pw, mem_symmDiff]
  by_cases hK : j ∈ K <;> by_cases hL : j ∈ L <;> simp [hK, hL]

section MeasurePreserving

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma mp_coord {β : Type*} [MeasurableSpace β] (ν : Measure β) [SigmaFinite ν]
    (g : Fin N → 𝒵 × 𝒵 → β) (hg : ∀ j, MeasurePreserving (g j) (P.prod P) ν) :
    MeasurePreserving (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => fun j => g j (x.1 j, x.2 j))
      ((dataLaw P N).prod (dataLaw P N)) (Measure.pi fun _ : Fin N => ν) := by
  have he := measurePreserving_arrowProdEquivProdArrow 𝒵 𝒵 (Fin N) (fun _ => P) (fun _ => P)
  have hpi := measurePreserving_pi (fun _ : Fin N => P.prod P) (fun _ => ν) hg
  convert hpi.comp he.symm using 1
  funext x j
  simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- `(S, Z) ↦ pw K Z S` maps `P^N ⊗ P^N` to `P^N`. -/
lemma mp_pw (K : Finset (Fin N)) :
    MeasurePreserving (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw K x.2 x.1)
      ((dataLaw P N).prod (dataLaw P N)) (dataLaw P N) := by
  classical
  have := mp_coord P P (fun j => if j ∈ K then Prod.snd else Prod.fst) fun j => by
    by_cases h : j ∈ K
    · simp only [h, ite_true]; exact measurePreserving_snd
    · simp only [h, ite_false]; exact measurePreserving_fst
  convert this using 1
  funext x j
  by_cases h : j ∈ K <;> simp [pw, h]

/-- Exchanging the coordinates in `K` between `S` and `Z` preserves `P^N ⊗ P^N`. -/
lemma mp_swapK (K : Finset (Fin N)) :
    MeasurePreserving (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => (pw K x.2 x.1, pw K x.1 x.2))
      ((dataLaw P N).prod (dataLaw P N)) ((dataLaw P N).prod (dataLaw P N)) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow 𝒵 𝒵 (Fin N) (fun _ => P) (fun _ => P)
  have h1 := mp_coord P (P.prod P) (fun j => if j ∈ K then Prod.swap else id) fun j => by
    by_cases h : j ∈ K
    · simp only [h, ite_true]; exact Measure.measurePreserving_swap
    · simp only [h, ite_false]; exact MeasurePreserving.id _
  convert he.comp h1 using 1
  funext x
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j ∈ K <;>
      simp [pw, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  · by_cases h : j ∈ K <;>
      simp [pw, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

end MeasurePreserving

/-- Change of variables along a measure-preserving map (vector-valued integrand). -/
lemma integral_comp_mpE {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → F} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `𝒫_K F = ∏_{i ∈ K} 𝒫_i F`: integrate out the coordinates in `K`. -/
def intOut (P : Measure 𝒵) (K : Finset (Fin N)) (F : (Fin N → 𝒵) → E) (s : Fin N → 𝒵) : E :=
  ∫ z, F (pw K z s) ∂(dataLaw P N)

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma intOut_empty (F : (Fin N → 𝒵) → E) : intOut P ∅ F = F := by
  funext s; simp [intOut, pw_empty]

lemma intOut_univ (F : (Fin N → 𝒵) → E) (s : Fin N → 𝒵) :
    intOut P univ F s = ∫ z, F z ∂(dataLaw P N) := by
  simp [intOut, pw_univ]

lemma memLp_comp_pw {p : ENNReal} {F : (Fin N → 𝒵) → E} (hF : MemLp F p (dataLaw P N))
    (K : Finset (Fin N)) :
    MemLp (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F (pw K x.2 x.1)) p
      ((dataLaw P N).prod (dataLaw P N)) :=
  hF.comp_measurePreserving (mp_pw P K)

lemma memLp_comp_fst {p : ENNReal} {F : (Fin N → 𝒵) → E} (hF : MemLp F p (dataLaw P N)) :
    MemLp (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F x.1) p
      ((dataLaw P N).prod (dataLaw P N)) :=
  hF.comp_measurePreserving measurePreserving_fst

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- `(E f)² ≤ E f²` for a real function on a probability space. -/
lemma sq_integral_le_integral_sq' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
    funext x; ring
  have i1 : Integrable (fun x => f x ^ 2 - 2 * c * f x) μ := hf2.sub (hf.const_mul _)
  rw [hexp, integral_add i1 (integrable_const _),
    integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul] at h0
  nlinarith

lemma ae_integrable_section {F : (Fin N → 𝒵) → E} (hF : Integrable F (dataLaw P N))
    (K : Finset (Fin N)) :
    ∀ᵐ s ∂(dataLaw P N), Integrable (fun z => F (pw K z s)) (dataLaw P N) := by
  have h : Integrable (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F (pw K x.2 x.1))
      ((dataLaw P N).prod (dataLaw P N)) := by
    rw [← memLp_one_iff_integrable] at hF ⊢
    exact memLp_comp_pw P hF K
  exact h.prod_right_ae

/-- `E⟪F, 𝒫_K H⟫ = ∫∫ ⟪F(S), H(pw K Z S)⟫`. -/
lemma integral_inner_intOut_right {F H : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (hH : MemLp H 2 (dataLaw P N)) (K : Finset (Fin N)) :
    ∫ s, ⟪F s, intOut P K H s⟫ ∂(dataLaw P N)
      = ∫ x, ⟪F x.1, H (pw K x.2 x.1)⟫ ∂((dataLaw P N).prod (dataLaw P N)) := by
  have hI := integrable_inner_of_memLp (memLp_comp_fst P hF) (memLp_comp_pw P hH K)
  rw [integral_prod _ hI]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_section P (hH.integrable (by norm_num)) K] with s hs
  exact (integral_inner hs (F s)).symm

/-- `E⟪𝒫_K F, H⟫ = ∫∫ ⟪F(S), H(pw K Z S)⟫` (via the swap of the coordinates in `K`). -/
lemma integral_inner_intOut_left {F H : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (hH : MemLp H 2 (dataLaw P N)) (K : Finset (Fin N)) :
    ∫ s, ⟪intOut P K F s, H s⟫ ∂(dataLaw P N)
      = ∫ x, ⟪F x.1, H (pw K x.2 x.1)⟫ ∂((dataLaw P N).prod (dataLaw P N)) := by
  have e1 : ∫ s, ⟪intOut P K F s, H s⟫ ∂(dataLaw P N) = ∫ s, ⟪H s, intOut P K F s⟫ ∂(dataLaw P N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun s => real_inner_comm _ _)
  rw [e1, integral_inner_intOut_right P hH hF K]
  have hI := integrable_inner_of_memLp (memLp_comp_fst P hF) (memLp_comp_pw P hH K)
  rw [← integral_comp_mpE (mp_swapK P K) hI.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [pw_swap_inv]
  exact real_inner_comm _ _

/-- Self-adjointness `E⟪𝒫_K F, H⟫ = E⟪F, 𝒫_K H⟫`. -/
lemma integral_inner_intOut_comm {F H : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (hH : MemLp H 2 (dataLaw P N)) (K : Finset (Fin N)) :
    ∫ s, ⟪intOut P K F s, H s⟫ ∂(dataLaw P N) = ∫ s, ⟪F s, intOut P K H s⟫ ∂(dataLaw P N) := by
  rw [integral_inner_intOut_left P hF hH, integral_inner_intOut_right P hF hH]

/-- Composition `𝒫_K 𝒫_L F = 𝒫_{K ∪ L} F` a.e.: the operators commute and are idempotent. -/
lemma intOut_intOut {F : (Fin N → 𝒵) → E} (hF : Integrable F (dataLaw P N))
    (K L : Finset (Fin N)) :
    intOut P K (intOut P L F) =ᵐ[dataLaw P N] intOut P (K ∪ L) F := by
  filter_upwards [ae_integrable_section P hF (K ∪ L)] with s hs
  simp only [intOut]
  simp_rw [pw_pw K L]
  have hc : Integrable (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F (pw (K ∪ L) (pw L x.2 x.1) s))
      ((dataLaw P N).prod (dataLaw P N)) :=
    (mp_pw P L).integrable_comp hs.aestronglyMeasurable |>.mpr hs
  rw [← integral_prod (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F (pw (K ∪ L) (pw L x.2 x.1) s)) hc]
  exact integral_comp_mpE (mp_pw P L) (g := fun w => F (pw (K ∪ L) w s)) hs.aestronglyMeasurable

lemma aestronglyMeasurable_intOut {F : (Fin N → 𝒵) → E}
    (hF : AEStronglyMeasurable F (dataLaw P N)) (K : Finset (Fin N)) :
    AEStronglyMeasurable (intOut P K F) (dataLaw P N) := by
  have h : AEStronglyMeasurable (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F (pw K x.2 x.1))
      ((dataLaw P N).prod (dataLaw P N)) := hF.comp_measurePreserving (mp_pw P K)
  exact h.integral_prod_right'

/-- `𝒫_K` maps `L²` to `L²` (conditional Jensen). -/
lemma memLp_intOut {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N)) (K : Finset (Fin N)) :
    MemLp (intOut P K F) 2 (dataLaw P N) := by
  have hmeas := aestronglyMeasurable_intOut P hF.aestronglyMeasurable K
  have hG : Integrable (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => ‖F (pw K x.2 x.1)‖ ^ 2)
      ((dataLaw P N).prod (dataLaw P N)) := integrable_norm_sq_of_memLp (memLp_comp_pw P hF K)
  have hφ := hG.integral_prod_left
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hφ.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_integrable_section P (hF.integrable (by norm_num)) K, hG.prod_right_ae]
    with s hs1 hs2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖intOut P K F s‖ ≤ ∫ z, ‖F (pw K z s)‖ ∂(dataLaw P N) := norm_integral_le_integral_norm _
  have h2 := sq_integral_le_integral_sq' hs1.norm hs2
  calc ‖intOut P K F s‖ ^ 2 ≤ (∫ z, ‖F (pw K z s)‖ ∂(dataLaw P N)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- `E⟪𝒫_K F, 𝒫_L G⟫ = E⟪F, 𝒫_{K ∪ L} G⟫`. -/
lemma integral_inner_intOut_intOut {F G : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (hG : MemLp G 2 (dataLaw P N)) (K L : Finset (Fin N)) :
    ∫ s, ⟪intOut P K F s, intOut P L G s⟫ ∂(dataLaw P N)
      = ∫ s, ⟪F s, intOut P (K ∪ L) G s⟫ ∂(dataLaw P N) := by
  rw [integral_inner_intOut_comm P hF (memLp_intOut P hG L) K]
  refine integral_congr_ae ?_
  filter_upwards [intOut_intOut P (hG.integrable (by norm_num)) K L] with s hs
  rw [hs]

/-- A.e. linearity of `𝒫_K` on finite linear combinations of integrable functions. -/
lemma intOut_finsum_ae {ι : Type*} (t : Finset ι) (c : ι → ℝ) {F : ι → (Fin N → 𝒵) → E}
    (hF : ∀ i ∈ t, Integrable (F i) (dataLaw P N)) (K : Finset (Fin N)) :
    intOut P K (fun s => ∑ i ∈ t, c i • F i s)
      =ᵐ[dataLaw P N] fun s => ∑ i ∈ t, c i • intOut P K (F i) s := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ i ∈ t, Integrable (fun z => F i (pw K z s)) (dataLaw P N) :=
    (Filter.eventually_all_finset t).2 fun i hi => ae_integrable_section P (hF i hi) K
  filter_upwards [h] with s hs
  simp only [intOut]
  rw [integral_finsetSum (μ := dataLaw P N) t (f := fun i z => c i • F i (pw K z s))
    fun i hi => (hs i hi).smul (c i)]
  exact sum_congr rfl fun i _ => integral_smul _ _

lemma intOut_sub_ae {F G : (Fin N → 𝒵) → E} (hF : Integrable F (dataLaw P N))
    (hG : Integrable G (dataLaw P N)) (K : Finset (Fin N)) :
    intOut P K (fun s => F s - G s) =ᵐ[dataLaw P N] fun s => intOut P K F s - intOut P K G s := by
  filter_upwards [ae_integrable_section P hF K, ae_integrable_section P hG K] with s h1 h2
  simp only [intOut]
  exact integral_sub h1 h2

/-! ### Interaction components -/

/-- `v_J F = ∏_{i∈J}(Id - 𝒫_i) ∏_{i∉J} 𝒫_i F`, expanded as `∑_{K ⊆ J} (-1)^{|K|} 𝒫_{K ∪ Jᶜ} F`
(`eq:interaction_components`). -/
def interaction (J : Finset (Fin N)) (F : (Fin N → 𝒵) → E) (s : Fin N → 𝒵) : E :=
  ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) • intOut P (K ∪ Jᶜ) F s

/-- Möbius form `v_J F = ∑_{A ⊆ J} (-1)^{|J \ A|} 𝒫_{Aᶜ} F`. -/
lemma interaction_eq (J : Finset (Fin N)) (F : (Fin N → 𝒵) → E) (s : Fin N → 𝒵) :
    interaction P J F s = ∑ A ∈ J.powerset, ((-1 : ℝ) ^ (J \ A).card) • intOut P Aᶜ F s := by
  unfold interaction
  refine sum_nbij' (fun K => J \ K) (fun A => J \ A) ?_ ?_ ?_ ?_ ?_
  · intro K _; simp
  · intro A _; simp
  · intro K hK; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hK)
  · intro A hA; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)
  · intro K hK
    have hKJ := mem_powerset.mp hK
    rw [Finset.sdiff_sdiff_eq_self hKJ]
    congr 2
    ext x; simp only [mem_union, mem_compl, mem_sdiff]
    constructor
    · rintro (h | h)
      · exact fun h' => h'.2 h
      · exact fun h' => h h'.1
    · intro h
      by_cases hx : x ∈ J
      · exact Or.inl (by by_contra h'; exact h ⟨hx, h'⟩)
      · exact Or.inr hx

/-- Complete decomposition `∑_J v_J F = F` (pointwise). -/
lemma sum_interaction (F : (Fin N → 𝒵) → E) (s : Fin N → 𝒵) :
    ∑ J ∈ (univ : Finset (Fin N)).powerset, interaction P J F s = F s := by
  simp_rw [interaction_eq]
  rw [mobius_powerset univ (fun A => intOut P Aᶜ F s), compl_univ, intOut_empty]

lemma interaction_empty (F : (Fin N → 𝒵) → E) (s : Fin N → 𝒵) :
    interaction P ∅ F s = ∫ z, F z ∂(dataLaw P N) := by
  simp [interaction, intOut_univ]

lemma memLp_interaction {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (J : Finset (Fin N)) : MemLp (interaction P J F) 2 (dataLaw P N) := by
  unfold interaction
  exact memLp_finsetSum _ fun K _ => (memLp_intOut P hF _).const_smul _

lemma interaction_finsum_ae {ι : Type*} (t : Finset ι) (c : ι → ℝ) {F : ι → (Fin N → 𝒵) → E}
    (hF : ∀ i ∈ t, Integrable (F i) (dataLaw P N)) (J : Finset (Fin N)) :
    interaction P J (fun s => ∑ i ∈ t, c i • F i s)
      =ᵐ[dataLaw P N] fun s => ∑ i ∈ t, c i • interaction P J (F i) s := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ J.powerset,
      intOut P (K ∪ Jᶜ) (fun s => ∑ i ∈ t, c i • F i s) s
        = ∑ i ∈ t, c i • intOut P (K ∪ Jᶜ) (F i) s :=
    (Filter.eventually_all_finset _).2 fun K _ => intOut_finsum_ae P t c hF _
  filter_upwards [h] with s hs
  simp only [interaction]
  rw [sum_congr rfl fun K hK => by rw [hs K hK]]
  simp_rw [smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun K _ => smul_comm _ _ _

lemma interaction_sub_ae {F G : (Fin N → 𝒵) → E} (hF : Integrable F (dataLaw P N))
    (hG : Integrable G (dataLaw P N)) (J : Finset (Fin N)) :
    interaction P J (fun s => F s - G s)
      =ᵐ[dataLaw P N] fun s => interaction P J F s - interaction P J G s := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ J.powerset,
      intOut P (K ∪ Jᶜ) (fun s => F s - G s) s
        = intOut P (K ∪ Jᶜ) F s - intOut P (K ∪ Jᶜ) G s :=
    (Filter.eventually_all_finset _).2 fun K _ => intOut_sub_ae P hF hG _
  filter_upwards [h] with s hs
  simp only [interaction]
  rw [sum_congr rfl fun K hK => by rw [hs K hK], ← sum_sub_distrib]
  exact sum_congr rfl fun K _ => smul_sub _ _ _

/-- `E⟪v_J F, 𝒫_{Bᶜ} G⟫ = ∑_{A ⊆ J} (-1)^{|J \ A|} E⟪F, 𝒫_{(A ∩ B)ᶜ} G⟫`. -/
lemma integral_inner_interaction_intOut_eq {F G : (Fin N → 𝒵) → E}
    (hF : MemLp F 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) (J B : Finset (Fin N)) :
    ∫ s, ⟪interaction P J F s, intOut P Bᶜ G s⟫ ∂(dataLaw P N)
      = ∑ A ∈ J.powerset, (-1 : ℝ) ^ (J \ A).card *
          ∫ s, ⟪F s, intOut P (A ∩ B)ᶜ G s⟫ ∂(dataLaw P N) := by
  simp_rw [interaction_eq, sum_inner, real_inner_smul_left]
  rw [integral_finsetSum _ fun A _ =>
    (integrable_inner_of_memLp (memLp_intOut P hF _) (memLp_intOut P hG _)).const_mul _]
  refine sum_congr rfl fun A _ => ?_
  rw [integral_const_mul, integral_inner_intOut_intOut P hF hG, compl_inter]

/-- `E⟪v_J F, 𝒫_{Bᶜ} G⟫ = [J ⊆ B] E⟪v_J F, G⟫`. -/
lemma integral_inner_interaction_intOut {F G : (Fin N → 𝒵) → E}
    (hF : MemLp F 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) (J B : Finset (Fin N)) :
    ∫ s, ⟪interaction P J F s, intOut P Bᶜ G s⟫ ∂(dataLaw P N)
      = if J ⊆ B then ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) else 0 := by
  have hG' : G = intOut P (univ : Finset (Fin N))ᶜ G := by rw [compl_univ, intOut_empty]
  by_cases hJB : J ⊆ B
  · rw [if_pos hJB]
    conv_rhs => rw [hG']
    rw [integral_inner_interaction_intOut_eq P hF hG, integral_inner_interaction_intOut_eq P hF hG]
    refine sum_congr rfl fun A hA => ?_
    have hAB : A ∩ B = A := inter_eq_left.mpr ((mem_powerset.mp hA).trans hJB)
    rw [hAB, inter_univ]
  · rw [if_neg hJB, integral_inner_interaction_intOut_eq P hF hG]
    obtain ⟨i, hiJ, hiB⟩ : ∃ i ∈ J, i ∉ B := by
      by_contra h; push_neg at h; exact hJB h
    have hpow : J.powerset = (insert i (J.erase i)).powerset := by rw [insert_erase hiJ]
    rw [hpow]
    refine sum_powerset_insert_cancel (notMem_erase i J) _ fun A hA => ?_
    have hiA : i ∉ A := fun h => notMem_erase i J (mem_powerset.mp hA h)
    have h1 : insert i A ∩ B = A ∩ B := by
      ext x; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | h, hB⟩
        · exact absurd hB hiB
        · exact ⟨h, hB⟩
      · rintro ⟨h, hB⟩; exact ⟨Or.inr h, hB⟩
    rw [h1, card_sdiff_insert_of_subset hiJ hiA, pow_succ]; ring

/-- Orthogonality: `E⟪v_J F, v_{J'} G⟫ = [J = J'] E⟪v_J F, G⟫`. -/
lemma integral_inner_interaction {F G : (Fin N → 𝒵) → E}
    (hF : MemLp F 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) (J J' : Finset (Fin N)) :
    ∫ s, ⟪interaction P J F s, interaction P J' G s⟫ ∂(dataLaw P N)
      = if J = J' then ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) else 0 := by
  simp_rw [interaction_eq P J' G, inner_sum, real_inner_smul_right]
  rw [integral_finsetSum _ fun B _ =>
    (integrable_inner_of_memLp (memLp_interaction P hF J) (memLp_intOut P hG _)).const_mul _]
  simp_rw [integral_const_mul, integral_inner_interaction_intOut P hF hG]
  have := sum_interval_sign J J'
  calc ∑ B ∈ J'.powerset, (-1 : ℝ) ^ (J' \ B).card *
        (if J ⊆ B then ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) else 0)
      = (∑ B ∈ J'.powerset, (if J ⊆ B then (-1 : ℝ) ^ (J' \ B).card else 0))
          * ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) := by
        rw [sum_mul]; refine sum_congr rfl fun B _ => ?_; split_ifs <;> ring
    _ = _ := by rw [this]; split_ifs <;> ring

lemma integral_norm_interaction_sq {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (J : Finset (Fin N)) :
    ∫ s, ‖interaction P J F s‖ ^ 2 ∂(dataLaw P N)
      = ∫ s, ⟪interaction P J F s, F s⟫ ∂(dataLaw P N) := by
  have h := integral_inner_interaction P hF hF J J
  rw [if_pos rfl] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => (real_inner_self_eq_norm_sq _).symm)

/-- `E⟪F, 𝒫_M F⟫ = ∑_{J ⊆ Mᶜ} E‖v_J F‖²`. -/
theorem integral_inner_intOut_self {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (M : Finset (Fin N)) :
    ∫ s, ⟪F s, intOut P M F s⟫ ∂(dataLaw P N)
      = ∑ J ∈ Mᶜ.powerset, ∫ s, ‖interaction P J F s‖ ^ 2 ∂(dataLaw P N) := by
  have hM : M = Mᶜᶜ := (compl_compl M).symm
  have hdec : (fun s => ⟪F s, intOut P M F s⟫)
      = fun s => ∑ J ∈ (univ : Finset (Fin N)).powerset, ⟪interaction P J F s, intOut P Mᶜᶜ F s⟫ := by
    funext s; rw [← sum_inner, sum_interaction, ← hM]
  rw [hdec, integral_finsetSum _ fun J _ =>
    integrable_inner_of_memLp (memLp_interaction P hF J) (memLp_intOut P hF _)]
  simp_rw [integral_inner_interaction_intOut P hF hF, integral_norm_interaction_sq P hF]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext J; simp

/-- Replacement identity: `E⟪F(S^K), G(S^L)⟫ = E⟪F, 𝒫_{K ∆ L} G⟫` on `P^N ⊗ P^N`
(`S^K = pw K S' S` replaces the coordinates in `K` by the independent copies). -/
theorem integral_inner_replace {F G : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (hG : MemLp G 2 (dataLaw P N)) (K L : Finset (Fin N)) :
    ∫ x, ⟪F (pw K x.2 x.1), G (pw L x.2 x.1)⟫ ∂((dataLaw P N).prod (dataLaw P N))
      = ∫ s, ⟪F s, intOut P (symmDiff K L) G s⟫ ∂(dataLaw P N) := by
  rw [integral_inner_intOut_right P hF hG]
  have hI := integrable_inner_of_memLp (memLp_comp_fst P hF) (memLp_comp_pw P hG (symmDiff K L))
  rw [← integral_comp_mpE (mp_swapK P K) hI.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [pw_symmDiff]

/-- Joint perturbation `Δ_I F (S, S') = ∑_{K ⊆ I} (-1)^{|K|} F(S^K)`. -/
def jointDiff (I : Finset (Fin N)) (F : (Fin N → 𝒵) → E)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) : E :=
  ∑ K ∈ I.powerset, ((-1 : ℝ) ^ K.card) • F (pw K x.2 x.1)

lemma memLp_jointDiff {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N)) (I : Finset (Fin N)) :
    MemLp (jointDiff I F) 2 ((dataLaw P N).prod (dataLaw P N)) := by
  unfold jointDiff
  exact memLp_finsetSum _ fun K _ => (memLp_comp_pw P hF K).const_smul _

/-- `eq:joint_replacement_identity` for one function: `E‖Δ_I F‖² = 2^{|I|} ∑_{J ⊇ I} E‖v_J F‖²`. -/
theorem integral_norm_jointDiff {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (I : Finset (Fin N)) :
    ∫ x, ‖jointDiff I F x‖ ^ 2 ∂((dataLaw P N).prod (dataLaw P N))
      = 2 ^ I.card * ∑ J ∈ univ.filter (fun J : Finset (Fin N) => I ⊆ J),
          ∫ s, ‖interaction P J F s‖ ^ 2 ∂(dataLaw P N) := by
  have hexp : (fun x => ‖jointDiff I F x‖ ^ 2) = fun x : (Fin N → 𝒵) × (Fin N → 𝒵) =>
      ∑ K ∈ I.powerset, ∑ L ∈ I.powerset, (-1 : ℝ) ^ (K.card + L.card) *
        ⟪F (pw K x.2 x.1), F (pw L x.2 x.1)⟫ := by
    funext x
    rw [← real_inner_self_eq_norm_sq, jointDiff, sum_inner]
    refine sum_congr rfl fun K _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun L _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, pow_add]; ring
  have hint : ∀ K L : Finset (Fin N), Integrable (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) =>
      ⟪F (pw K x.2 x.1), F (pw L x.2 x.1)⟫) ((dataLaw P N).prod (dataLaw P N)) := fun K L =>
    integrable_inner_of_memLp (memLp_comp_pw P hF K) (memLp_comp_pw P hF L)
  rw [hexp, integral_finsetSum _ fun K _ => integrable_finsetSum _ fun L _ => (hint K L).const_mul _]
  simp_rw [integral_finsetSum _ fun L _ => (hint _ L).const_mul _, integral_const_mul,
    integral_inner_replace P hF hF]
  rw [sum_symmDiff_sign I (fun M => ∫ s, ⟪F s, intOut P M F s⟫ ∂(dataLaw P N))]
  simp_rw [integral_inner_intOut_self P hF]
  rw [sum_sign_disjoint]

/-- If `F` depends only on the coordinates in `A` and `J ⊄ A`, then `v_J F = 0`. -/
theorem interaction_eq_zero_of_dependsOn {F : (Fin N → 𝒵) → E} {A : Finset (Fin N)}
    (hF : ∀ s s' : Fin N → 𝒵, (∀ j ∈ A, s j = s' j) → F s = F s') {J : Finset (Fin N)}
    (hJ : ¬ J ⊆ A) (s : Fin N → 𝒵) : interaction P J F s = 0 := by
  rw [interaction_eq]
  obtain ⟨i, hiJ, hiA⟩ : ∃ i ∈ J, i ∉ A := by
    by_contra h; push_neg at h; exact hJ h
  have hpow : J.powerset = (insert i (J.erase i)).powerset := by rw [insert_erase hiJ]
  rw [hpow]
  refine sum_powerset_insert_cancel (notMem_erase i J) _ fun B hB => ?_
  have hiB : i ∉ B := fun h => notMem_erase i J (mem_powerset.mp hB h)
  have hint : intOut P (insert i B)ᶜ F s = intOut P Bᶜ F s := by
    unfold intOut
    congr 1; funext z
    refine hF _ _ fun j hj => ?_
    have hji : j ≠ i := fun h => hiA (h ▸ hj)
    simp [pw, hji]
  rw [hint, card_sdiff_insert_of_subset hiJ hiB, pow_succ, mul_neg_one, neg_smul, neg_neg]

end

end EMA
