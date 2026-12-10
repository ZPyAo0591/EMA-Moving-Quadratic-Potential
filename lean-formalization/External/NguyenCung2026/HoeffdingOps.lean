/-
Operator calculus on `P^N` used by the stability concentration theorem
(Theorem 1 and Corollary 6 of `nguyencung2026algorithmic`, step (a) of the proof of
`thm:independent_exposure_bound`).

On top of `EMA.Auxiliary.Hoeffding`:

* `intOut_congr_ae`, `interaction_congr_ae` : the operators respect a.e. equality;
* `interaction_intOut` : `P_J E_M = [M ∩ J = ∅] P_J`;
* `interaction_interaction` : `P_J P_K = [J = K] P_J`;
* `integral_inner_interaction_right` : `E⟪F, P_J G⟫ = E⟪P_J F, G⟫`;
* `integral_inner_intOut_eq_sum` : `E⟪F, E_M G⟫ = ∑_{J ⊆ Mᶜ} E⟪P_J F, G⟫`;
* `lap` (the product Laplacian `𝓛 = ∑_k D_k`) and `lapInv` (`𝓛⁻¹ = ∑_{J ≠ ∅} |J|⁻¹ P_J`),
  with `P_J 𝓛 = |J| P_J`, `P_J 𝓛⁻¹ = |J|⁻¹ P_J` and `𝓛⁻¹ 𝓛 u = u - E u`;
* the Dirichlet identities `E[∂_k u ∂_k v] = 2 E[u D_k v]` and the energy bound
  `E[u 𝓛 u] ≥ E[(u - E u)²]` (eq. (4.1)–(4.3) of the reference).

All functions are real valued here.
-/
import EMA.Auxiliary.Hoeffding

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}

lemma inner_real_eq (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `∑_{B ⊆ K} [(B ∪ Kᶜ) ∩ J = ∅] (-1)^{|B|} = [J = K]`. -/
lemma sum_powerset_disjoint_sign (J K : Finset (Fin N)) :
    ∑ B ∈ K.powerset, (if Disjoint (B ∪ Kᶜ) J then (-1 : ℝ) ^ B.card else 0)
      = if J = K then 1 else 0 := by
  by_cases hJK : J ⊆ K
  · have hfilt : ∀ B ∈ K.powerset, (if Disjoint (B ∪ Kᶜ) J then (-1 : ℝ) ^ B.card else 0)
        = if Disjoint B J then (-1 : ℝ) ^ B.card else 0 := by
      intro B _
      congr 1
      apply propext
      rw [disjoint_union_left]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rw [disjoint_left]
        intro x hx hxJ
        exact (mem_compl.mp hx) (hJK hxJ)
    rw [sum_congr rfl hfilt, ← sum_filter]
    have hset : K.powerset.filter (fun B => Disjoint B J) = (K \ J).powerset := by
      ext B; simp only [mem_filter, mem_powerset, subset_sdiff]
    rw [hset]
    have h := Finset.sum_powerset_neg_one_pow_card (x := K \ J)
    have h' : ∑ m ∈ (K \ J).powerset, (-1 : ℝ) ^ m.card = if K \ J = ∅ then 1 else 0 := by
      exact_mod_cast h
    rw [h']
    by_cases hKJ : K \ J = ∅
    · have : J = K := by
        apply le_antisymm hJK
        intro x hx
        by_contra hxJ
        have : x ∈ K \ J := mem_sdiff.mpr ⟨hx, hxJ⟩
        rw [hKJ] at this; exact absurd this (notMem_empty x)
      simp [hKJ, this]
    · have : J ≠ K := by
        rintro rfl; exact hKJ (by simp)
      simp [hKJ, this]
  · obtain ⟨j, hjJ, hjK⟩ : ∃ j ∈ J, j ∉ K := by
      by_contra h; push_neg at h; exact hJK h
    have hne : J ≠ K := by rintro rfl; exact hjK hjJ
    rw [if_neg hne]
    refine sum_eq_zero fun B _ => ?_
    rw [if_neg]
    rw [disjoint_left]
    push_neg
    exact ⟨j, mem_union_right _ (mem_compl.mpr hjK), hjJ⟩

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Precomposition with a replacement map preserves a.e. equality. -/
lemma comp_pw_ae {F G : (Fin N → 𝒵) → E} (h : F =ᵐ[dataLaw P N] G) (K : Finset (Fin N)) :
    (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => F (pw K x.2 x.1))
      =ᵐ[(dataLaw P N).prod (dataLaw P N)] fun x => G (pw K x.2 x.1) :=
  (mp_pw P K).quasiMeasurePreserving.ae_eq_comp h

lemma intOut_congr_ae {F G : (Fin N → 𝒵) → E} (h : F =ᵐ[dataLaw P N] G) (K : Finset (Fin N)) :
    intOut P K F =ᵐ[dataLaw P N] intOut P K G := by
  have h3 := Measure.ae_ae_of_ae_prod (comp_pw_ae P h K)
  filter_upwards [h3] with s hs
  exact integral_congr_ae hs

lemma interaction_congr_ae {F G : (Fin N → 𝒵) → E} (h : F =ᵐ[dataLaw P N] G)
    (J : Finset (Fin N)) : interaction P J F =ᵐ[dataLaw P N] interaction P J G := by
  have h' : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ J.powerset,
      intOut P (K ∪ Jᶜ) F s = intOut P (K ∪ Jᶜ) G s :=
    (Filter.eventually_all_finset _).2 fun K _ => intOut_congr_ae P h _
  filter_upwards [h'] with s hs
  simp only [interaction]
  exact sum_congr rfl fun K hK => by rw [hs K hK]

lemma intOut_add_ae {F G : (Fin N → 𝒵) → E} (hF : Integrable F (dataLaw P N))
    (hG : Integrable G (dataLaw P N)) (K : Finset (Fin N)) :
    intOut P K (fun s => F s + G s) =ᵐ[dataLaw P N] fun s => intOut P K F s + intOut P K G s := by
  filter_upwards [ae_integrable_section P hF K, ae_integrable_section P hG K] with s h1 h2
  simp only [intOut]
  exact integral_add h1 h2

lemma interaction_add_ae {F G : (Fin N → 𝒵) → E} (hF : Integrable F (dataLaw P N))
    (hG : Integrable G (dataLaw P N)) (J : Finset (Fin N)) :
    interaction P J (fun s => F s + G s)
      =ᵐ[dataLaw P N] fun s => interaction P J F s + interaction P J G s := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ J.powerset,
      intOut P (K ∪ Jᶜ) (fun s => F s + G s) s
        = intOut P (K ∪ Jᶜ) F s + intOut P (K ∪ Jᶜ) G s :=
    (Filter.eventually_all_finset _).2 fun K _ => intOut_add_ae P hF hG _
  filter_upwards [h] with s hs
  simp only [interaction]
  rw [sum_congr rfl fun K hK => by rw [hs K hK], ← sum_add_distrib]
  exact sum_congr rfl fun K _ => smul_add _ _ _

/-- `P_J E_M = [M ∩ J = ∅] P_J`. -/
lemma interaction_intOut {H : (Fin N → 𝒵) → E} (hH : Integrable H (dataLaw P N))
    (J M : Finset (Fin N)) :
    interaction P J (intOut P M H) =ᵐ[dataLaw P N]
      if Disjoint M J then interaction P J H else 0 := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ J.powerset,
      intOut P (K ∪ Jᶜ) (intOut P M H) s = intOut P (K ∪ Jᶜ ∪ M) H s :=
    (Filter.eventually_all_finset _).2 fun K _ => intOut_intOut P hH _ _
  filter_upwards [h] with s hs
  simp only [interaction]
  rw [sum_congr rfl fun K hK => by rw [hs K hK]]
  split_ifs with hMJ
  · refine sum_congr rfl fun K _ => ?_
    have : K ∪ Jᶜ ∪ M = K ∪ Jᶜ := by
      apply union_eq_left.mpr
      intro x hx
      exact mem_union_right _ (mem_compl.mpr fun hxJ => disjoint_left.mp hMJ hx hxJ)
    rw [this]
  · obtain ⟨k, hkM, hkJ⟩ := not_disjoint_iff.mp hMJ
    rw [Pi.zero_apply]
    have hpow : J.powerset = (insert k (J.erase k)).powerset := by rw [insert_erase hkJ]
    rw [hpow]
    refine sum_powerset_insert_cancel (notMem_erase k J) _ fun B hB => ?_
    have hkB : k ∉ B := fun h => notMem_erase k J (mem_powerset.mp hB h)
    have hset : insert k B ∪ Jᶜ ∪ M = B ∪ Jᶜ ∪ M := by
      ext x; simp only [mem_union, mem_insert]
      by_cases hx : x = k
      · subst hx; simp [hkM]
      · simp [hx]
    rw [hset, card_insert_of_notMem hkB, pow_succ, mul_neg_one, neg_smul]

lemma integrable_intOut {F : (Fin N → 𝒵) → E} (hF : MemLp F 2 (dataLaw P N))
    (K : Finset (Fin N)) : Integrable (intOut P K F) (dataLaw P N) :=
  (memLp_intOut P hF K).integrable (by norm_num)

/-- `P_J P_K = [J = K] P_J`. -/
lemma interaction_interaction {H : (Fin N → 𝒵) → E} (hH : MemLp H 2 (dataLaw P N))
    (J K : Finset (Fin N)) :
    interaction P J (interaction P K H) =ᵐ[dataLaw P N]
      if J = K then interaction P J H else 0 := by
  have h1 := interaction_finsum_ae P K.powerset (fun B => (-1 : ℝ) ^ B.card)
    (F := fun B => intOut P (B ∪ Kᶜ) H) (fun B _ => integrable_intOut P hH _) J
  have h2 : ∀ᵐ s ∂(dataLaw P N), ∀ B ∈ K.powerset,
      interaction P J (intOut P (B ∪ Kᶜ) H) s
        = (if Disjoint (B ∪ Kᶜ) J then interaction P J H else 0) s :=
    (Filter.eventually_all_finset _).2 fun B _ =>
      interaction_intOut P (hH.integrable (by norm_num)) J _
  have hdef : interaction P K H = fun s => ∑ B ∈ K.powerset, (-1 : ℝ) ^ B.card •
      intOut P (B ∪ Kᶜ) H s := rfl
  filter_upwards [h1, h2] with s hs1 hs2
  rw [hdef, hs1, sum_congr rfl fun B hB => by rw [hs2 B hB]]
  have : ∑ B ∈ K.powerset, (-1 : ℝ) ^ B.card •
      (if Disjoint (B ∪ Kᶜ) J then interaction P J H else 0) s
      = (∑ B ∈ K.powerset, (if Disjoint (B ∪ Kᶜ) J then (-1 : ℝ) ^ B.card else 0))
          • interaction P J H s := by
    rw [sum_smul]
    refine sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  rw [this, sum_powerset_disjoint_sign]
  split_ifs <;> simp

/-- `E⟪F, P_J G⟫ = E⟪P_J F, G⟫`. -/
lemma integral_inner_interaction_right {F G : (Fin N → 𝒵) → E}
    (hF : MemLp F 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) (J : Finset (Fin N)) :
    ∫ s, ⟪F s, interaction P J G s⟫ ∂(dataLaw P N)
      = ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) := by
  have hdec : (fun s => ⟪F s, interaction P J G s⟫) = fun s =>
      ∑ J' ∈ (univ : Finset (Fin N)).powerset, ⟪interaction P J' F s, interaction P J G s⟫ := by
    funext s; rw [← sum_inner, sum_interaction]
  rw [hdec, integral_finsetSum _ fun J' _ =>
    integrable_inner_of_memLp (memLp_interaction P hF J') (memLp_interaction P hG J)]
  simp_rw [integral_inner_interaction P hF hG]
  rw [sum_ite_eq']
  simp

/-- `E⟪F, E_M G⟫ = ∑_{J ⊆ Mᶜ} E⟪P_J F, G⟫`. -/
lemma integral_inner_intOut_eq_sum {F G : (Fin N → 𝒵) → E}
    (hF : MemLp F 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) (M : Finset (Fin N)) :
    ∫ s, ⟪F s, intOut P M G s⟫ ∂(dataLaw P N)
      = ∑ J ∈ Mᶜ.powerset, ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) := by
  have hM : M = Mᶜᶜ := (compl_compl M).symm
  have hdec : (fun s => ⟪F s, intOut P M G s⟫)
      = fun s => ∑ J ∈ (univ : Finset (Fin N)).powerset,
          ⟪interaction P J F s, intOut P Mᶜᶜ G s⟫ := by
    funext s; rw [← sum_inner, sum_interaction, ← hM]
  rw [hdec, integral_finsetSum _ fun J _ =>
    integrable_inner_of_memLp (memLp_interaction P hF J) (memLp_intOut P hG _)]
  simp_rw [integral_inner_interaction_intOut P hF hG]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext J; simp

/-- `E⟪F, G⟫ = ∑_J E⟪P_J F, G⟫`. -/
lemma integral_inner_eq_sum {F G : (Fin N → 𝒵) → E}
    (hF : MemLp F 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) :
    ∫ s, ⟪F s, G s⟫ ∂(dataLaw P N)
      = ∑ J : Finset (Fin N), ∫ s, ⟪interaction P J F s, G s⟫ ∂(dataLaw P N) := by
  have h := integral_inner_intOut_eq_sum P hF hG ∅
  rw [intOut_empty, compl_empty, powerset_univ] at h
  exact h

end General

/-! ### The product Laplacian and its inverse (real valued) -/

/-- `𝓛⁻¹ F = ∑_{J ≠ ∅} |J|⁻¹ P_J F` (the `J = ∅` term has coefficient `0⁻¹ = 0`). -/
def lapInv (F : (Fin N → 𝒵) → ℝ) (s : Fin N → 𝒵) : ℝ :=
  ∑ J : Finset (Fin N), ((J.card : ℝ)⁻¹) • interaction P J F s

/-- The product Laplacian `𝓛 F = ∑_k (F - E_k F)`. -/
def lap (F : (Fin N → 𝒵) → ℝ) (s : Fin N → 𝒵) : ℝ :=
  ∑ k : Fin N, (F s - intOut P {k} F s)

lemma memLp_lapInv {F : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N)) :
    MemLp (lapInv P F) 2 (dataLaw P N) := by
  exact memLp_finsetSum (f := fun J s => ((J.card : ℝ)⁻¹) • interaction P J F s) univ
    fun J _ => (memLp_interaction P hF J).const_smul ((J.card : ℝ)⁻¹)

lemma memLp_lap {F : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N)) :
    MemLp (lap P F) 2 (dataLaw P N) := by
  exact memLp_finsetSum (f := fun k s => F s - intOut P {k} F s) univ
    fun k _ => hF.sub (memLp_intOut P hF _)

/-- `P_J 𝓛⁻¹ F = |J|⁻¹ P_J F`. -/
lemma interaction_lapInv {F : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N))
    (J : Finset (Fin N)) :
    interaction P J (lapInv P F) =ᵐ[dataLaw P N] fun s => (J.card : ℝ)⁻¹ * interaction P J F s := by
  have h1 := interaction_finsum_ae P (univ : Finset (Finset (Fin N)))
    (fun K => ((K.card : ℝ)⁻¹)) (F := fun K => interaction P K F)
    (fun K _ => (memLp_interaction P hF K).integrable (by norm_num)) J
  have h2 : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ (univ : Finset (Finset (Fin N))),
      interaction P J (interaction P K F) s = (if J = K then interaction P J F else 0) s :=
    (Filter.eventually_all_finset _).2 fun K _ => interaction_interaction P hF J K
  filter_upwards [h1, h2] with s hs1 hs2
  have hdef : lapInv P F = fun s => ∑ K : Finset (Fin N), ((K.card : ℝ)⁻¹) •
      interaction P K F s := rfl
  rw [hdef, hs1, sum_congr rfl fun K hK => by rw [hs2 K hK]]
  rw [sum_eq_single J]
  · simp
  · intro K _ hKJ; rw [if_neg (Ne.symm hKJ)]; simp
  · intro h; exact absurd (mem_univ J) h

/-- `P_J 𝓛 F = |J| P_J F`. -/
lemma interaction_lap {F : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N))
    (J : Finset (Fin N)) :
    interaction P J (lap P F) =ᵐ[dataLaw P N] fun s => (J.card : ℝ) * interaction P J F s := by
  have hint : ∀ k : Fin N, Integrable (fun s => F s - intOut P {k} F s) (dataLaw P N) :=
    fun k => (hF.sub (memLp_intOut P hF _)).integrable (by norm_num)
  have h1 := interaction_finsum_ae P (univ : Finset (Fin N)) (fun _ => (1 : ℝ))
    (F := fun k s => F s - intOut P {k} F s) (fun k _ => hint k) J
  have h2 : ∀ᵐ s ∂(dataLaw P N), ∀ k ∈ (univ : Finset (Fin N)),
      interaction P J (fun s => F s - intOut P {k} F s) s
        = interaction P J F s - interaction P J (intOut P {k} F) s :=
    (Filter.eventually_all_finset _).2 fun k _ =>
      interaction_sub_ae P (hF.integrable (by norm_num)) (integrable_intOut P hF _) J
  have h3 : ∀ᵐ s ∂(dataLaw P N), ∀ k ∈ (univ : Finset (Fin N)),
      interaction P J (intOut P {k} F) s
        = (if Disjoint {k} J then interaction P J F else 0) s :=
    (Filter.eventually_all_finset _).2 fun k _ =>
      interaction_intOut P (hF.integrable (by norm_num)) J _
  have hdef : lap P F = fun s => ∑ k : Fin N, (1 : ℝ) • (F s - intOut P {k} F s) := by
    funext s; simp [lap]
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  rw [hdef, hs1]
  have : ∀ k ∈ (univ : Finset (Fin N)), (1 : ℝ) • interaction P J
      (fun s => F s - intOut P {k} F s) s = if k ∈ J then interaction P J F s else 0 := by
    intro k hk
    rw [one_smul, hs2 k hk, hs3 k hk]
    by_cases hkJ : k ∈ J
    · rw [if_neg (by simpa using hkJ), if_pos hkJ]; simp
    · rw [if_pos (by simpa using hkJ), if_neg hkJ]; simp
  rw [sum_congr rfl this, ← sum_filter, sum_const]
  simp [nsmul_eq_mul, filter_mem_eq_inter]

/-- `𝓛⁻¹ 𝓛 u = u - E u`. -/
lemma lapInv_lap {u : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N)) :
    lapInv P (lap P u) =ᵐ[dataLaw P N] fun s => u s - ∫ z, u z ∂(dataLaw P N) := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ J ∈ (univ : Finset (Finset (Fin N))),
      interaction P J (lap P u) s = (J.card : ℝ) * interaction P J u s :=
    (Filter.eventually_all_finset _).2 fun J _ => interaction_lap P hu J
  filter_upwards [h] with s hs
  simp only [lapInv]
  rw [sum_congr rfl fun J hJ => by rw [hs J hJ]]
  have hsplit : ∀ J : Finset (Fin N), ((J.card : ℝ)⁻¹) • ((J.card : ℝ) * interaction P J u s)
      = (if J = ∅ then 0 else interaction P J u s) := by
    intro J
    by_cases hJ : J = ∅
    · simp [hJ]
    · have : (J.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hJ))
      rw [if_neg hJ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
  rw [sum_congr rfl fun J _ => hsplit J]
  have htot := sum_interaction P u s
  rw [powerset_univ] at htot
  rw [← sum_add_sum_compl {∅}] at htot
  simp only [sum_singleton, interaction_empty] at htot
  have hrest : ∑ J : Finset (Fin N), (if J = ∅ then (0 : ℝ) else interaction P J u s)
      = ∑ J ∈ ({∅} : Finset (Finset (Fin N)))ᶜ, interaction P J u s := by
    rw [← sum_add_sum_compl {∅}]
    simp only [sum_singleton, if_true, zero_add]
    refine sum_congr rfl fun J hJ => ?_
    rw [if_neg (by simpa using hJ)]
  rw [hrest]
  linarith

/-! ### Dirichlet identities -/

/-- `∂_k u (s, s') = u(s) - u(s^{(k)})`. -/
lemma jointDiff_singleton (k : Fin N) (u : (Fin N → 𝒵) → ℝ)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) :
    jointDiff {k} u x = u x.1 - u (pw {k} x.2 x.1) := by
  have h : ({k} : Finset (Fin N)) = insert k ∅ := rfl
  rw [jointDiff, h, sum_powerset_insert (notMem_empty k)]
  simp [pw_empty, sub_eq_add_neg]

lemma jointDiff_singleton' (k : Fin N) (u : (Fin N → 𝒵) → ℝ)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) :
    jointDiff {k} u x = u (pw ∅ x.2 x.1) - u (pw {k} x.2 x.1) := by
  rw [jointDiff_singleton, pw_empty]

/-- Eq. (4.2): `E[∂_k u ∂_k v] = 2 E[u (v - E_k v)]`. -/
lemma integral_jointDiff_mul {u v : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N))
    (hv : MemLp v 2 (dataLaw P N)) (k : Fin N) :
    ∫ x, jointDiff {k} u x * jointDiff {k} v x ∂((dataLaw P N).prod (dataLaw P N))
      = 2 * ∫ s, u s * (v s - intOut P {k} v s) ∂(dataLaw P N) := by
  have hrep : ∀ K L : Finset (Fin N),
      ∫ x, u (pw K x.2 x.1) * v (pw L x.2 x.1) ∂((dataLaw P N).prod (dataLaw P N))
        = ∫ s, u s * intOut P (symmDiff K L) v s ∂(dataLaw P N) := by
    intro K L
    have := integral_inner_replace P hu hv K L
    simp only [inner_real_eq] at this
    exact this
  have hint : ∀ K L : Finset (Fin N), Integrable
      (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => u (pw K x.2 x.1) * v (pw L x.2 x.1))
      ((dataLaw P N).prod (dataLaw P N)) := fun K L =>
    (memLp_comp_pw P hu K).integrable_mul (memLp_comp_pw P hv L)
  have hexp : (fun x => jointDiff {k} u x * jointDiff {k} v x) =
      fun x : (Fin N → 𝒵) × (Fin N → 𝒵) =>
        (u (pw ∅ x.2 x.1) * v (pw ∅ x.2 x.1) - u (pw ∅ x.2 x.1) * v (pw {k} x.2 x.1))
        - (u (pw {k} x.2 x.1) * v (pw ∅ x.2 x.1) - u (pw {k} x.2 x.1) * v (pw {k} x.2 x.1)) := by
    funext x; rw [jointDiff_singleton, jointDiff_singleton, pw_empty]; ring
  have e1 := integral_sub ((hint ∅ ∅).sub (hint ∅ {k})) ((hint {k} ∅).sub (hint {k} {k}))
  have e2 := integral_sub (hint ∅ ∅) (hint ∅ {k})
  have e3 := integral_sub (hint {k} ∅) (hint {k} {k})
  simp only [Pi.sub_apply] at e1
  rw [hexp, e1, e2, e3, hrep, hrep, hrep, hrep]
  have s1 : symmDiff (∅ : Finset (Fin N)) {k} = {k} := by ext; simp [mem_symmDiff]
  have s2 : symmDiff ({k} : Finset (Fin N)) ∅ = {k} := by ext; simp [mem_symmDiff]
  simp only [symmDiff_self, bot_eq_empty, s1, s2, intOut_empty]
  have h1 : Integrable (fun s => u s * v s) (dataLaw P N) := hu.integrable_mul hv
  have h2 : Integrable (fun s => u s * intOut P {k} v s) (dataLaw P N) :=
    hu.integrable_mul (memLp_intOut P hv _)
  rw [show (fun s => u s * (v s - intOut P {k} v s)) = fun s => u s * v s - u s * intOut P {k} v s
    by funext s; ring, integral_sub h1 h2]
  ring

/-- `E[(u - E_k u) v] = E[u (v - E_k v)]`. -/
lemma integral_sub_intOut_mul_comm {u v : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N))
    (hv : MemLp v 2 (dataLaw P N)) (K : Finset (Fin N)) :
    ∫ s, (u s - intOut P K u s) * v s ∂(dataLaw P N)
      = ∫ s, u s * (v s - intOut P K v s) ∂(dataLaw P N) := by
  have hc := integral_inner_intOut_comm P hu hv K
  simp only [inner_real_eq] at hc
  have i1 : Integrable (fun s => u s * v s) (dataLaw P N) := hu.integrable_mul hv
  have i2 : Integrable (fun s => intOut P K u s * v s) (dataLaw P N) :=
    (memLp_intOut P hu _).integrable_mul hv
  have i3 : Integrable (fun s => u s * intOut P K v s) (dataLaw P N) :=
    hu.integrable_mul (memLp_intOut P hv _)
  rw [show (fun s => (u s - intOut P K u s) * v s) = fun s => u s * v s - intOut P K u s * v s
    by funext s; ring, integral_sub i1 i2,
    show (fun s => u s * (v s - intOut P K v s)) = fun s => u s * v s - u s * intOut P K v s
    by funext s; ring, integral_sub i1 i3, hc]

/-- `E[(𝓛 u) v] = ∑_k E[u (v - E_k v)] = E[u 𝓛 v]`. -/
lemma integral_lap_mul {u v : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N))
    (hv : MemLp v 2 (dataLaw P N)) :
    ∫ s, lap P u s * v s ∂(dataLaw P N)
      = ∑ k : Fin N, ∫ s, u s * (v s - intOut P {k} v s) ∂(dataLaw P N) := by
  simp only [lap, sum_mul]
  rw [integral_finsetSum (f := fun k s => (u s - intOut P {k} u s) * v s) _
    fun k _ => (hu.sub (memLp_intOut P hu _)).integrable_mul hv]
  exact sum_congr rfl fun k _ => integral_sub_intOut_mul_comm P hu hv {k}

/-- The squared Hoeffding decomposition `E u² = ∑_J E (P_J u)²`. -/
lemma integral_sq_eq_sum {u : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N)) :
    ∫ s, u s ^ 2 ∂(dataLaw P N) = ∑ J : Finset (Fin N), ∫ s, interaction P J u s ^ 2 ∂(dataLaw P N) := by
  have h := integral_inner_intOut_self P hu ∅
  rw [intOut_empty, compl_empty, powerset_univ] at h
  simp only [inner_real_eq, Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)

/-- `½ E (∂_k u)² = ∑_{J ∋ k} E (P_J u)²`. -/
lemma integral_jointDiff_singleton_sq {u : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N))
    (k : Fin N) :
    ∫ x, jointDiff {k} u x ^ 2 ∂((dataLaw P N).prod (dataLaw P N))
      = 2 * ∑ J ∈ univ.filter (fun J : Finset (Fin N) => k ∈ J),
          ∫ s, interaction P J u s ^ 2 ∂(dataLaw P N) := by
  have h := integral_norm_jointDiff P hu {k}
  simp only [Real.norm_eq_abs, sq_abs, card_singleton, pow_one, singleton_subset_iff] at h
  exact h

/-- Eq. (4.1): `E[u 𝓛 u] = ∑_J |J| E (P_J u)²`. -/
lemma integral_mul_lap_self {u : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N)) :
    ∫ s, lap P u s * u s ∂(dataLaw P N)
      = ∑ J : Finset (Fin N), (J.card : ℝ) * ∫ s, interaction P J u s ^ 2 ∂(dataLaw P N) := by
  rw [integral_lap_mul P hu hu]
  have hk : ∀ k : Fin N, ∫ s, u s * (u s - intOut P {k} u s) ∂(dataLaw P N)
      = ∑ J ∈ univ.filter (fun J : Finset (Fin N) => k ∈ J),
          ∫ s, interaction P J u s ^ 2 ∂(dataLaw P N) := by
    intro k
    have h1 := integral_jointDiff_mul P hu hu k
    have h2 := integral_jointDiff_singleton_sq P hu k
    have h3 : ∫ x, jointDiff {k} u x * jointDiff {k} u x ∂((dataLaw P N).prod (dataLaw P N))
        = ∫ x, jointDiff {k} u x ^ 2 ∂((dataLaw P N).prod (dataLaw P N)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    linarith
  rw [sum_congr rfl fun k _ => hk k]
  rw [sum_comm' (t' := univ) (s' := fun J => J)]
  · refine sum_congr rfl fun J _ => ?_
    rw [sum_const, nsmul_eq_mul]
  · intro k J; simp

/-- Energy bound `E[u 𝓛 u] ≥ E[(u - E u)²] = E u² - (E u)²`. -/
lemma integral_mul_lap_self_ge {u : (Fin N → 𝒵) → ℝ} (hu : MemLp u 2 (dataLaw P N)) :
    ∫ s, u s ^ 2 ∂(dataLaw P N) - (∫ s, u s ∂(dataLaw P N)) ^ 2
      ≤ ∫ s, lap P u s * u s ∂(dataLaw P N) := by
  rw [integral_mul_lap_self P hu, integral_sq_eq_sum P hu, ← sum_add_sum_compl {∅},
    ← sum_add_sum_compl {∅} (fun J : Finset (Fin N) => (J.card : ℝ) * _)]
  simp only [sum_singleton, card_empty, Nat.cast_zero, zero_mul, zero_add]
  have h0 : ∫ s, interaction P ∅ u s ^ 2 ∂(dataLaw P N) = (∫ s, u s ∂(dataLaw P N)) ^ 2 := by
    simp only [interaction_empty, integral_const, probReal_univ, one_smul]
  rw [h0, add_sub_cancel_left]
  refine sum_le_sum fun J hJ => ?_
  have hJ' : J ≠ ∅ := by simpa using hJ
  have hc : (1 : ℝ) ≤ J.card := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hJ'))
  have hnn : 0 ≤ ∫ s, interaction P J u s ^ 2 ∂(dataLaw P N) :=
    integral_nonneg fun s => sq_nonneg _
  nlinarith

end

end EMA
