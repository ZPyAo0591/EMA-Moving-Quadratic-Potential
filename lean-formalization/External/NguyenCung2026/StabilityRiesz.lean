/-
Mixed replacement operators for the stability concentration theorem
(Section 4.1 of `nguyencung2026algorithmic`; real-valued functions on `P^N`).

* `rieszOp P i j f = R_{ij} f = ½ ∂_i ∂_j 𝓛⁻¹ f` on `P^N ⊗ P^N`.
* `sum_integral_rieszOp_sq_le` : the `L²` contraction of Lemma 3,
  `∑_{i ≠ j} c_{ij} E (R_{ij} f)² ≤ E f²` for weights `0 ≤ c_{ij} ≤ 1`.
* `kSum P i j f = 𝓛⁻¹ f + ∑_{K ⊆ [N] \ {i,j}} c_K E_K 𝓛⁻¹ f`, with the product-noise weights
  `c_K = ∫₀¹ ρ^{|C| - |K|} (1 - ρ)^{|K|} dρ`, which is the expansion of eq. (4.9):
  `½ ∂_i ∂_j kSum = K_{ij} f`, and `P_J kSum = (|J| - 1)⁻¹ P_J f` for `J ⊇ {i,j}`.
* `integral_abs_jointDiff_kSum_le` : Lemma 7, `E|K_{ij} f| ≤ 2 E|R_{ij} f|`.
* `integral_mul_eq_sum_jointDiff` : the reconstruction identity (4.12) for one function `h_i`
  with `E[h_i | S_{-i}] = 0` and `E[h_i | Z_i] = 0`.
* `abs_integral_sum_mul_le` : `|E[(∑_i h_i) f]| ≤ 2 ∑_{i ≠ j} γ_{ij} E|R_{ij} f|`.
-/
import External.NguyenCung2026.HoeffdingOps

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}

lemma pw_comm {K L : Finset (Fin N)} (h : Disjoint K L) (a b s : Fin N → 𝒵) :
    pw L a (pw K b s) = pw K b (pw L a s) := by
  funext j; simp only [pw]
  by_cases hL : j ∈ L
  · have hK : j ∉ K := fun hK => disjoint_left.mp h hK hL
    simp [hL, hK]
  · simp [hL]

lemma sum_powerset_singleton' {M : Type*} [AddCommMonoid M] (j : Fin N)
    (f : Finset (Fin N) → M) :
    ∑ A ∈ ({j} : Finset (Fin N)).powerset, f A = f ∅ + f {j} := by
  have h : ({j} : Finset (Fin N)) = insert j ∅ := rfl
  rw [h, sum_powerset_insert (notMem_empty j)]
  simp

lemma sum_powerset_pair {M : Type*} [AddCommMonoid M] {i j : Fin N} (hij : i ≠ j)
    (f : Finset (Fin N) → M) :
    ∑ A ∈ ({i, j} : Finset (Fin N)).powerset, f A = (f ∅ + f {j}) + (f {i} + f {i, j}) := by
  rw [sum_powerset_insert (by simpa using hij), sum_powerset_singleton',
    sum_powerset_singleton']
  simp

/-- Sums over `Mᶜ.powerset` as indicator sums. -/
lemma sum_powerset_compl_eq {M : Type*} [AddCommMonoid M] (A : Finset (Fin N))
    (a : Finset (Fin N) → M) :
    ∑ J ∈ Aᶜ.powerset, a J = ∑ J : Finset (Fin N), if Disjoint J A then a J else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext J; simp [subset_compl_iff_disjoint_right]

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

/-! ### The operators `R_{ij}` and the `L²` contraction (Lemma 3) -/

/-- `R_{ij} f = ½ ∂_i ∂_j 𝓛⁻¹ f`. -/
def rieszOp (i j : Fin N) (f : (Fin N → 𝒵) → ℝ) (x : (Fin N → 𝒵) × (Fin N → 𝒵)) : ℝ :=
  (1 / 2 : ℝ) * jointDiff {i, j} (lapInv P f) x

lemma memLp_rieszOp {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N)) (i j : Fin N) :
    MemLp (rieszOp P i j f) 2 ((dataLaw P N).prod (dataLaw P N)) :=
  (memLp_jointDiff P (memLp_lapInv P hf) _).const_mul _

lemma integral_rieszOp_sq {i j : Fin N} (hij : i ≠ j) {f : (Fin N → 𝒵) → ℝ}
    (hf : MemLp f 2 (dataLaw P N)) :
    ∫ x, rieszOp P i j f x ^ 2 ∂((dataLaw P N).prod (dataLaw P N))
      = ∑ J ∈ univ.filter (fun J : Finset (Fin N) => {i, j} ⊆ J),
          ((J.card : ℝ)⁻¹) ^ 2 * ∫ s, interaction P J f s ^ 2 ∂(dataLaw P N) := by
  have h := integral_norm_jointDiff P (memLp_lapInv P hf) {i, j}
  simp only [Real.norm_eq_abs, sq_abs, card_pair hij] at h
  have hJ : ∀ J : Finset (Fin N), ∫ s, interaction P J (lapInv P f) s ^ 2 ∂(dataLaw P N)
      = ((J.card : ℝ)⁻¹) ^ 2 * ∫ s, interaction P J f s ^ 2 ∂(dataLaw P N) := by
    intro J
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [interaction_lapInv P hf J] with s hs
    rw [hs]; ring
  simp only [hJ] at h
  have : (fun x => rieszOp P i j f x ^ 2)
      = fun x => (1 / 4 : ℝ) * jointDiff {i, j} (lapInv P f) x ^ 2 := by
    funext x; simp only [rieszOp]; ring
  rw [this, integral_const_mul, h]
  ring

lemma sum_ite_mem_mem (J : Finset (Fin N)) (x : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i ∈ J ∧ j ∈ J then x else 0) = (J.card : ℝ) ^ 2 * x := by
  have hfilt : (univ.filter fun i : Fin N => i ∈ J) = J := by ext j; simp
  have h1 : ∀ i : Fin N, ∑ j : Fin N, (if i ∈ J ∧ j ∈ J then x else 0)
      = if i ∈ J then (J.card : ℝ) * x else 0 := by
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, true_and, ite_true]
      rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul]
    · simp [hi]
  simp only [h1]
  rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul]
  ring

/-- Lemma 3 (`L²` contraction): `∑_{i ≠ j} c_{ij} E (R_{ij} f)² ≤ E f²` for `0 ≤ c ≤ 1`. -/
theorem sum_integral_rieszOp_sq_le {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N))
    (c : Fin N → Fin N → ℝ) (hc1 : ∀ i j, c i j ≤ 1) :
    ∑ i, ∑ j, (if i = j then 0
        else c i j * ∫ x, rieszOp P i j f x ^ 2 ∂((dataLaw P N).prod (dataLaw P N)))
      ≤ ∫ s, f s ^ 2 ∂(dataLaw P N) := by
  set b : Finset (Fin N) → ℝ := fun J => ∫ s, interaction P J f s ^ 2 ∂(dataLaw P N) with hb_def
  have hb : ∀ J, 0 ≤ b J := fun J => integral_nonneg fun s => sq_nonneg _
  have hterm : ∀ i j, (if i = j then 0
      else c i j * ∫ x, rieszOp P i j f x ^ 2 ∂((dataLaw P N).prod (dataLaw P N)))
      ≤ ∑ J : Finset (Fin N), if i ∈ J ∧ j ∈ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0 := by
    intro i j
    split_ifs with hij
    · exact sum_nonneg fun J _ => by split_ifs <;> [exact mul_nonneg (sq_nonneg _) (hb J); rfl]
    · rw [integral_rieszOp_sq P hij hf, sum_filter]
      have hnn : 0 ≤ ∑ J : Finset (Fin N),
          (if {i, j} ⊆ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0) :=
        sum_nonneg fun J _ => by split_ifs <;> [exact mul_nonneg (sq_nonneg _) (hb J); rfl]
      have hnn' : 0 ≤ ∫ x, rieszOp P i j f x ^ 2 ∂((dataLaw P N).prod (dataLaw P N)) :=
        integral_nonneg fun x => sq_nonneg _
      calc c i j * ∑ J : Finset (Fin N),
            (if {i, j} ⊆ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0)
          ≤ 1 * ∑ J : Finset (Fin N),
            (if {i, j} ⊆ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0) :=
            mul_le_mul_of_nonneg_right (hc1 i j) hnn
        _ = _ := by
          rw [one_mul]
          refine sum_congr rfl fun J _ => ?_
          by_cases h1 : i ∈ J <;> by_cases h2 : j ∈ J <;> simp [h1, h2, insert_subset_iff]
  calc ∑ i, ∑ j, (if i = j then 0
        else c i j * ∫ x, rieszOp P i j f x ^ 2 ∂((dataLaw P N).prod (dataLaw P N)))
      ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ J : Finset (Fin N),
          (if i ∈ J ∧ j ∈ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = ∑ J : Finset (Fin N), (J.card : ℝ) ^ 2 * (((J.card : ℝ)⁻¹) ^ 2 * b J) := by
        have hc : ∀ i : Fin N, ∑ j : Fin N, ∑ J : Finset (Fin N),
            (if i ∈ J ∧ j ∈ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0)
            = ∑ J : Finset (Fin N), ∑ j : Fin N,
              (if i ∈ J ∧ j ∈ J then ((J.card : ℝ)⁻¹) ^ 2 * b J else 0) := fun i => sum_comm
        rw [sum_congr rfl fun i _ => hc i, sum_comm]
        exact sum_congr rfl fun J _ => sum_ite_mem_mem J _
    _ ≤ ∑ J : Finset (Fin N), b J := by
        refine sum_le_sum fun J _ => ?_
        by_cases hJ : (J.card : ℝ) = 0
        · rw [hJ]; simp [hb J]
        · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hJ, one_pow, one_mul]
    _ = ∫ s, f s ^ 2 ∂(dataLaw P N) := (integral_sq_eq_sum P hf).symm

/-! ### Averaging in the coordinates outside `{i, j}` is an `L¹` contraction -/

lemma mp_replaceFst (K : Finset (Fin N)) :
    MeasurePreserving
      (fun q : ((Fin N → 𝒵) × (Fin N → 𝒵)) × (Fin N → 𝒵) => (pw K q.2 q.1.1, q.1.2))
      (((dataLaw P N).prod (dataLaw P N)).prod (dataLaw P N))
      ((dataLaw P N).prod (dataLaw P N)) := by
  set ν := dataLaw P N
  have h1 := measurePreserving_prodAssoc ν ν ν
  have h2 : MeasurePreserving
      (Prod.map id Prod.swap : (Fin N → 𝒵) × (Fin N → 𝒵) × (Fin N → 𝒵) → _)
      (ν.prod (ν.prod ν)) (ν.prod (ν.prod ν)) :=
    (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  have h3 := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν ν ν)
  have h4 : MeasurePreserving
      (Prod.map (fun y : (Fin N → 𝒵) × (Fin N → 𝒵) => pw K y.2 y.1) id)
      ((ν.prod ν).prod ν) (ν.prod ν) := (mp_pw P K).prod (MeasurePreserving.id ν)
  have := h4.comp (h3.comp (h2.comp h1))
  convert this using 1
  funext q; rfl

/-- `E|∂_I (E_K G)| ≤ E|∂_I G|` when `K ∩ I = ∅` (Jensen). -/
theorem integral_abs_jointDiff_intOut_le {G : (Fin N → 𝒵) → ℝ} (hG : MemLp G 2 (dataLaw P N))
    (I K : Finset (Fin N)) (hKI : Disjoint K I) :
    ∫ x, |jointDiff I (intOut P K G) x| ∂((dataLaw P N).prod (dataLaw P N))
      ≤ ∫ x, |jointDiff I G x| ∂((dataLaw P N).prod (dataLaw P N)) := by
  set ν := dataLaw P N with hν
  have hmp := mp_replaceFst P K
  have hJG : Integrable (fun x => |jointDiff I G x|) (ν.prod ν) :=
    ((memLp_jointDiff P hG I).integrable (by norm_num)).abs
  have hcomp : Integrable (fun q : ((Fin N → 𝒵) × (Fin N → 𝒵)) × (Fin N → 𝒵) =>
      |jointDiff I G (pw K q.2 q.1.1, q.1.2)|) ((ν.prod ν).prod ν) :=
    (hmp.integrable_comp hJG.aestronglyMeasurable).mpr hJG
  have hsec : ∀ᵐ x ∂(ν.prod ν), ∀ L ∈ I.powerset,
      Integrable (fun z => G (pw K z (pw L x.2 x.1))) ν :=
    (Filter.eventually_all_finset _).2 fun L _ =>
      (mp_pw P L).quasiMeasurePreserving.ae
        (ae_integrable_section P (hG.integrable (by norm_num)) K)
  have hpt : ∀ᵐ x ∂(ν.prod ν), |jointDiff I (intOut P K G) x|
      ≤ ∫ z, |jointDiff I G (pw K z x.1, x.2)| ∂ν := by
    filter_upwards [hsec] with x hx
    have e1 : (fun z => jointDiff I G (pw K z x.1, x.2)) = fun z =>
        ∑ L ∈ I.powerset, ((-1 : ℝ) ^ L.card) • G (pw K z (pw L x.2 x.1)) := by
      funext z; simp only [jointDiff]
      exact sum_congr rfl fun L hL => by
        rw [pw_comm (disjoint_of_subset_right (mem_powerset.mp hL) hKI)]
    have heq : jointDiff I (intOut P K G) x = ∫ z, jointDiff I G (pw K z x.1, x.2) ∂ν := by
      rw [e1, integral_finsetSum (f := fun L z => ((-1 : ℝ) ^ L.card) • G (pw K z (pw L x.2 x.1)))
        _ fun L hL => by simpa only [smul_eq_mul] using (hx L hL).const_mul ((-1 : ℝ) ^ L.card)]
      simp only [jointDiff, intOut, integral_smul]
      rfl
    rw [heq]
    exact abs_integral_le_integral_abs
  calc ∫ x, |jointDiff I (intOut P K G) x| ∂(ν.prod ν)
      ≤ ∫ x, ∫ z, |jointDiff I G (pw K z x.1, x.2)| ∂ν ∂(ν.prod ν) :=
        integral_mono_ae ((memLp_jointDiff P (memLp_intOut P hG K) I).integrable
          (by norm_num)).abs hcomp.integral_prod_left hpt
    _ = ∫ q, |jointDiff I G (pw K q.2 q.1.1, q.1.2)| ∂((ν.prod ν).prod ν) :=
        (integral_prod _ hcomp).symm
    _ = ∫ x, |jointDiff I G x| ∂(ν.prod ν) :=
        integral_comp_mpE hmp (g := fun x => |jointDiff I G x|) hJG.aestronglyMeasurable

/-! ### Product-noise weights and the operator `K_{ij}` (Lemma 7) -/

/-- `c(m, k) = ∫₀¹ ρ^{m-k} (1-ρ)^k dρ`. -/
def noiseCoef (m k : ℕ) : ℝ := ∫ ρ in (0 : ℝ)..1, ρ ^ (m - k) * (1 - ρ) ^ k

lemma noiseCoef_nonneg (m k : ℕ) : 0 ≤ noiseCoef m k :=
  intervalIntegral.integral_nonneg zero_le_one fun ρ hρ =>
    mul_nonneg (pow_nonneg hρ.1 _) (pow_nonneg (sub_nonneg.mpr hρ.2) _)

/-- `∑_{K ⊆ S} c(m, |K|) = 1/(m - |S| + 1)`. -/
lemma sum_noiseCoef {α : Type*} (S : Finset α) {m : ℕ} (hS : S.card ≤ m) :
    ∑ K ∈ S.powerset, noiseCoef m K.card = 1 / (((m - S.card : ℕ) : ℝ) + 1) := by
  unfold noiseCoef
  have hsum := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (s := S.powerset) (f := fun K ρ => ρ ^ (m - K.card) * (1 - ρ) ^ K.card)
    fun K _ => by apply Continuous.intervalIntegrable; fun_prop
  rw [← hsum]
  have hpt : ∀ ρ : ℝ, ∑ K ∈ S.powerset, ρ ^ (m - K.card) * (1 - ρ) ^ K.card
      = ρ ^ (m - S.card) := by
    intro ρ
    have : ∀ K ∈ S.powerset, ρ ^ (m - K.card) * (1 - ρ) ^ K.card
        = ρ ^ (m - S.card) * ((1 - ρ) ^ K.card * ρ ^ (S.card - K.card)) := by
      intro K hK
      have hKS : K.card ≤ S.card := card_le_card (mem_powerset.mp hK)
      rw [show m - K.card = (m - S.card) + (S.card - K.card) by omega, pow_add]; ring
    rw [sum_congr rfl this, ← mul_sum, sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow, mul_one]
  simp_rw [hpt]
  rw [integral_pow]
  simp

/-- `kSum P i j f = 𝓛⁻¹ f + ∑_{K ⊆ [N] \ {i,j}} c_K E_K 𝓛⁻¹ f`; `½ ∂_i∂_j kSum = K_{ij} f`. -/
def kSum (i j : Fin N) (f : (Fin N → 𝒵) → ℝ) (s : Fin N → 𝒵) : ℝ :=
  lapInv P f s + ∑ K ∈ (univ \ {i, j} : Finset (Fin N)).powerset,
    noiseCoef (univ \ {i, j} : Finset (Fin N)).card K.card • intOut P K (lapInv P f) s

lemma memLp_kSum {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N)) (i j : Fin N) :
    MemLp (kSum P i j f) 2 (dataLaw P N) := by
  have h1 := memLp_lapInv P hf
  have h2 := memLp_finsetSum
    (f := fun K s => noiseCoef (univ \ {i, j} : Finset (Fin N)).card K.card •
      intOut P K (lapInv P f) s) (univ \ {i, j} : Finset (Fin N)).powerset
    fun K _ => (memLp_intOut P h1 K).const_smul
      (noiseCoef (univ \ {i, j} : Finset (Fin N)).card K.card)
  exact h1.add h2

lemma intOut_interaction_of_disjoint {F : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N))
    {M J : Finset (Fin N)} (hMJ : Disjoint M J) :
    intOut P M (interaction P J F) =ᵐ[dataLaw P N] interaction P J F := by
  have h1 := intOut_finsum_ae P J.powerset (fun K => (-1 : ℝ) ^ K.card)
    (F := fun K => intOut P (K ∪ Jᶜ) F) (fun K _ => integrable_intOut P hF _) M
  have h2 : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ J.powerset,
      intOut P M (intOut P (K ∪ Jᶜ) F) s = intOut P (M ∪ (K ∪ Jᶜ)) F s :=
    (Filter.eventually_all_finset _).2 fun K _ => intOut_intOut P (hF.integrable (by norm_num)) _ _
  have hdef : interaction P J F = fun s => ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card •
      intOut P (K ∪ Jᶜ) F s := rfl
  filter_upwards [h1, h2] with s hs1 hs2
  rw [hdef, hs1]
  refine sum_congr rfl fun K hK => ?_
  rw [hs2 K hK]
  congr 2
  apply union_eq_right.mpr
  intro x hx
  exact mem_union_right _ (mem_compl.mpr fun hxJ => disjoint_left.mp hMJ hx hxJ)

/-- `P_J kSum = (|J| - 1)⁻¹ P_J f` for `J ⊇ {i, j}`. -/
lemma interaction_kSum {i j : Fin N} (hij : i ≠ j) {f : (Fin N → 𝒵) → ℝ}
    (hf : MemLp f 2 (dataLaw P N)) {J : Finset (Fin N)} (hJ : {i, j} ⊆ J) :
    interaction P J (kSum P i j f)
      =ᵐ[dataLaw P N] fun s => ((J.card : ℝ) - 1)⁻¹ * interaction P J f s := by
  set C : Finset (Fin N) := univ \ {i, j} with hC
  set L := lapInv P f with hL
  have hLm := memLp_lapInv P hf
  have hsum_m := memLp_finsetSum (f := fun K s => noiseCoef C.card K.card •
      intOut P K L s) C.powerset fun K _ =>
        (memLp_intOut P hLm K).const_smul (noiseCoef C.card K.card)
  have h1 := interaction_add_ae P (hLm.integrable (by norm_num))
    (hsum_m.integrable (by norm_num)) J
  have h2 := interaction_finsum_ae P C.powerset (fun K => noiseCoef C.card K.card)
    (F := fun K => intOut P K L) (fun K _ => integrable_intOut P hLm K) J
  have h3 : ∀ᵐ s ∂(dataLaw P N), ∀ K ∈ C.powerset,
      interaction P J (intOut P K L) s = (if Disjoint K J then interaction P J L else 0) s :=
    (Filter.eventually_all_finset _).2 fun K _ =>
      interaction_intOut P (hLm.integrable (by norm_num)) J K
  have h4 := interaction_lapInv P hf J
  have hdef : kSum P i j f = fun s => L s + ∑ K ∈ C.powerset, noiseCoef C.card K.card •
      intOut P K L s := rfl
  -- the combinatorial weight
  have hJ2 : 2 ≤ J.card := by
    have := card_le_card hJ; rwa [card_pair hij] at this
  have hJN : J.card ≤ N := by simpa using card_le_univ J
  have hCJ : C \ J = univ \ J := by
    ext x; simp only [hC, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun hx => h (hJ hx), h⟩
  have hCcard : C.card = N - 2 := by
    rw [hC, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
  have hCJcard : (C \ J).card = N - J.card := by
    rw [hCJ, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hweight : ∑ K ∈ C.powerset, (if Disjoint K J then noiseCoef C.card K.card else 0)
      = 1 / ((J.card : ℝ) - 1) := by
    rw [← sum_filter]
    have hset : C.powerset.filter (fun K => Disjoint K J) = (C \ J).powerset := by
      ext K; simp only [mem_filter, mem_powerset, subset_sdiff]
    rw [hset, sum_noiseCoef (C \ J) (card_le_card sdiff_subset)]
    congr 1
    rw [hCcard, hCJcard, show N - 2 - (N - J.card) = J.card - 2 by omega]
    rw [Nat.cast_sub hJ2]; push_cast; ring
  filter_upwards [h1, h2, h3, h4] with s hs1 hs2 hs3 hs4
  rw [hdef, hs1, hs2, sum_congr rfl fun K hK => by rw [hs3 K hK], hs4]
  have : ∑ K ∈ C.powerset, noiseCoef C.card K.card •
      (if Disjoint K J then interaction P J L else 0) s
      = (∑ K ∈ C.powerset, (if Disjoint K J then noiseCoef C.card K.card else 0))
          * interaction P J L s := by
    rw [sum_mul]
    refine sum_congr rfl fun K _ => ?_
    split_ifs <;> simp
  rw [this, hweight, hs4]
  have hc1 : (J.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ J.card := by exact_mod_cast hJ2
    linarith
  have hc0 : (J.card : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ J.card := by exact_mod_cast hJ2
    linarith
  field_simp
  ring

lemma jointDiff_add_sum (I : Finset (Fin N)) (F : (Fin N → 𝒵) → ℝ) {ι : Type*} (t : Finset ι)
    (c : ι → ℝ) (G : ι → (Fin N → 𝒵) → ℝ) (x : (Fin N → 𝒵) × (Fin N → 𝒵)) :
    jointDiff I (fun s => F s + ∑ k ∈ t, c k • G k s) x
      = jointDiff I F x + ∑ k ∈ t, c k * jointDiff I (G k) x := by
  simp only [jointDiff, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun L _ => by ring

/-- Lemma 7: `E|½ ∂_i∂_j kSum| ≤ 2 E|R_{ij} f|`. -/
theorem integral_abs_jointDiff_kSum_le {i j : Fin N} (hij : i ≠ j) {f : (Fin N → 𝒵) → ℝ}
    (hf : MemLp f 2 (dataLaw P N)) :
    ∫ x, |(1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x| ∂((dataLaw P N).prod (dataLaw P N))
      ≤ 2 * ∫ x, |rieszOp P i j f x| ∂((dataLaw P N).prod (dataLaw P N)) := by
  set C : Finset (Fin N) := univ \ {i, j} with hC
  set L := lapInv P f with hL
  set ν2 := (dataLaw P N).prod (dataLaw P N) with hν2
  have hLm := memLp_lapInv P hf
  have hint : ∀ K, Integrable (fun x => |(1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x|) ν2 :=
    fun K => (((memLp_jointDiff P (memLp_intOut P hLm K) _).const_mul (1 / 2 : ℝ)).integrable
      (by norm_num)).abs
  have hR : Integrable (fun x => |rieszOp P i j f x|) ν2 :=
    ((memLp_rieszOp P hf i j).integrable (by norm_num)).abs
  have hpt : ∀ x, |(1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x|
      ≤ |rieszOp P i j f x| + ∑ K ∈ C.powerset,
          noiseCoef C.card K.card * |(1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x| := by
    intro x
    have he : (1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x = rieszOp P i j f x
        + ∑ K ∈ C.powerset, noiseCoef C.card K.card *
            ((1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x) := by
      have : kSum P i j f = fun s => L s + ∑ K ∈ C.powerset, noiseCoef C.card K.card •
          intOut P K L s := rfl
      rw [this, jointDiff_add_sum, rieszOp, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun K _ => by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
    exact le_of_eq (sum_congr rfl fun K _ => by
      rw [abs_mul, abs_of_nonneg (noiseCoef_nonneg _ _)])
  have hK : ∀ K ∈ C.powerset,
      ∫ x, |(1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x| ∂ν2
        ≤ ∫ x, |rieszOp P i j f x| ∂ν2 := by
    intro K hKC
    have hdis : Disjoint K {i, j} := by
      have := mem_powerset.mp hKC
      rw [hC] at this
      exact disjoint_of_subset_left this sdiff_disjoint
    have h1 := integral_abs_jointDiff_intOut_le P hLm {i, j} K hdis
    simp only [rieszOp, abs_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hsum1 : ∑ K ∈ C.powerset, noiseCoef C.card K.card = 1 := by
    rw [sum_noiseCoef C le_rfl, Nat.sub_self]; norm_num
  have hrhs : Integrable (fun x => |rieszOp P i j f x| + ∑ K ∈ C.powerset,
      noiseCoef C.card K.card * |(1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x|) ν2 :=
    hR.add (integrable_finsetSum _ fun K _ => (hint K).const_mul _)
  calc ∫ x, |(1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x| ∂ν2
      ≤ ∫ x, (|rieszOp P i j f x| + ∑ K ∈ C.powerset,
          noiseCoef C.card K.card * |(1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x|) ∂ν2 :=
        integral_mono (((memLp_jointDiff P (memLp_kSum P hf i j) _).const_mul (1 / 2 : ℝ)).integrable
          (by norm_num)).abs hrhs hpt
    _ = ∫ x, |rieszOp P i j f x| ∂ν2 + ∑ K ∈ C.powerset, noiseCoef C.card K.card *
          ∫ x, |(1 / 2 : ℝ) * jointDiff {i, j} (intOut P K L) x| ∂ν2 := by
        rw [integral_add hR (integrable_finsetSum _ fun K _ => (hint K).const_mul _),
          integral_finsetSum _ fun K _ => (hint K).const_mul _]
        simp_rw [integral_const_mul]
    _ ≤ ∫ x, |rieszOp P i j f x| ∂ν2 + ∑ K ∈ C.powerset, noiseCoef C.card K.card *
          ∫ x, |rieszOp P i j f x| ∂ν2 :=
        add_le_add le_rfl (sum_le_sum fun K hKC =>
          mul_le_mul_of_nonneg_left (hK K hKC) (noiseCoef_nonneg _ _))
    _ = 2 * ∫ x, |rieszOp P i j f x| ∂ν2 := by
        rw [← sum_mul, hsum1]; ring

/-! ### Reconstruction of the dependent sum (eq. (4.12)) -/

lemma jointDiff_pair {i j : Fin N} (hij : i ≠ j) (G : (Fin N → 𝒵) → ℝ)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) :
    jointDiff {i, j} G x = G (pw ∅ x.2 x.1) - G (pw {j} x.2 x.1) - G (pw {i} x.2 x.1)
      + G (pw {i, j} x.2 x.1) := by
  rw [jointDiff, sum_powerset_pair hij]
  simp [card_pair hij]
  ring

/-- `½ E[∂_j h · ∂_i∂_j G] = ∑_{J ⊇ {i,j}} E[P_J h · G]`. -/
theorem half_integral_jointDiff_mul_pair {i j : Fin N} (hij : i ≠ j)
    {h G : (Fin N → 𝒵) → ℝ} (hh : MemLp h 2 (dataLaw P N)) (hG : MemLp G 2 (dataLaw P N)) :
    (1 / 2 : ℝ) * ∫ x, jointDiff {j} h x * jointDiff {i, j} G x
        ∂((dataLaw P N).prod (dataLaw P N))
      = ∑ J : Finset (Fin N),
          if i ∈ J ∧ j ∈ J then ∫ s, interaction P J h s * G s ∂(dataLaw P N) else 0 := by
  set ν := dataLaw P N
  set e : Finset (Fin N) → ℝ := fun M => ∫ s, h s * intOut P M G s ∂ν with he
  have hrep : ∀ K L : Finset (Fin N),
      ∫ x, h (pw K x.2 x.1) * G (pw L x.2 x.1) ∂(ν.prod ν) = e (symmDiff K L) := by
    intro K L
    have := integral_inner_replace P hh hG K L
    simp only [inner_real_eq] at this
    exact this
  have hint : ∀ K L : Finset (Fin N), Integrable
      (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => h (pw K x.2 x.1) * G (pw L x.2 x.1)) (ν.prod ν) :=
    fun K L => (memLp_comp_pw P hh K).integrable_mul (memLp_comp_pw P hG L)
  have hexp : (fun x => jointDiff {j} h x * jointDiff {i, j} G x) = fun x =>
      ∑ K ∈ ({j} : Finset (Fin N)).powerset, ∑ L ∈ ({i, j} : Finset (Fin N)).powerset,
        (-1 : ℝ) ^ (K.card + L.card) * (h (pw K x.2 x.1) * G (pw L x.2 x.1)) := by
    funext x
    simp only [jointDiff, smul_eq_mul, sum_mul_sum, pow_add]
    exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by ring
  rw [hexp, integral_finsetSum _ fun K _ =>
    integrable_finsetSum _ fun L _ => (hint K L).const_mul _]
  simp_rw [integral_finsetSum _ fun L _ => (hint _ L).const_mul _, integral_const_mul, hrep]
  have s1 : symmDiff (∅ : Finset (Fin N)) ∅ = ∅ := by ext; simp [mem_symmDiff]
  have s2 : symmDiff (∅ : Finset (Fin N)) {j} = {j} := by ext; simp [mem_symmDiff]
  have s3 : symmDiff (∅ : Finset (Fin N)) {i} = {i} := by ext; simp [mem_symmDiff]
  have s4 : symmDiff (∅ : Finset (Fin N)) {i, j} = {i, j} := by ext; simp [mem_symmDiff]
  have s5 : symmDiff ({j} : Finset (Fin N)) ∅ = {j} := by ext; simp [mem_symmDiff]
  have s6 : symmDiff ({j} : Finset (Fin N)) {j} = ∅ := by ext; simp [mem_symmDiff]
  have s7 : symmDiff ({j} : Finset (Fin N)) {i} = {i, j} := by
    ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
    by_cases hx : x = i <;> by_cases hy : x = j <;> simp_all
  have s8 : symmDiff ({j} : Finset (Fin N)) {i, j} = {i} := by
    ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
    by_cases hx : x = i <;> by_cases hy : x = j <;> simp_all
  rw [sum_powerset_singleton', sum_powerset_pair hij, sum_powerset_pair hij]
  simp only [s1, s2, s3, s4, s5, s6, s7, s8, card_empty, card_singleton, card_pair hij]
  have heM : ∀ M : Finset (Fin N), e M = ∑ J : Finset (Fin N),
      if Disjoint J M then ∫ s, interaction P J h s * G s ∂ν else 0 := by
    intro M
    have := integral_inner_intOut_eq_sum P hh hG M
    simp only [inner_real_eq] at this
    rw [he]; dsimp only
    rw [this, sum_powerset_compl_eq]
  rw [heM ∅, heM {j}, heM {i}, heM {i, j}]
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
    simp [hi, hj, disjoint_singleton_right, disjoint_insert_right] <;> ring

lemma sum_erase_ite_mem (i : Fin N) (J : Finset (Fin N)) (c : ℝ) :
    ∑ j ∈ univ.erase i, (if i ∈ J ∧ j ∈ J then c else 0)
      = if i ∈ J then ((J.card : ℝ) - 1) * c else 0 := by
  by_cases hi : i ∈ J
  · simp only [hi, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.erase i).filter (fun j => j ∈ J) = J.erase i := by
      ext x; simp [and_comm]
    rw [this, card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    simp
  · simp [hi]

/-- Eq. (4.12) for one function: if `E[h | S_{-i}] = 0` and `E[h | Z_i] = 0`, then
`E[h f] = ∑_{j ≠ i} E[∂_j h · K_{ij} f]` with `K_{ij} f = ½ ∂_i ∂_j kSum`. -/
theorem integral_mul_eq_sum_jointDiff {i : Fin N} {h f : (Fin N → 𝒵) → ℝ}
    (hh : MemLp h 2 (dataLaw P N)) (hf : MemLp f 2 (dataLaw P N))
    (hc1 : intOut P {i} h =ᵐ[dataLaw P N] 0) (hc2 : intOut P {i}ᶜ h =ᵐ[dataLaw P N] 0) :
    ∫ s, h s * f s ∂(dataLaw P N)
      = ∑ j ∈ univ.erase i, (1 / 2 : ℝ) * ∫ x, jointDiff {j} h x * jointDiff {i, j} (kSum P i j f) x
          ∂((dataLaw P N).prod (dataLaw P N)) := by
  set ν := dataLaw P N
  set a : Finset (Fin N) → ℝ := fun J => ∫ s, interaction P J h s * f s ∂ν with ha
  have hzero : ∀ J : Finset (Fin N), (i ∉ J ∨ J.card ≤ 1) → a J = 0 := by
    intro J hJ
    have e1 : a J = ∫ s, h s * interaction P J f s ∂ν := by
      have := integral_inner_interaction_right P hh hf J
      simp only [inner_real_eq] at this
      rw [ha]; exact this.symm
    obtain ⟨M, hMJ, hM0⟩ : ∃ M : Finset (Fin N), Disjoint M J ∧ intOut P M h =ᵐ[ν] 0 := by
      by_cases hiJ : i ∈ J
      · refine ⟨{i}ᶜ, ?_, hc2⟩
        have hcard : J.card ≤ 1 := hJ.resolve_left (not_not.mpr hiJ)
        rw [disjoint_left]
        intro x hx hxJ
        exact (mem_compl.mp hx) (mem_singleton.mpr (card_le_one.mp hcard x hxJ i hiJ))
      · exact ⟨{i}, disjoint_singleton_left.mpr hiJ, hc1⟩
    have hPJ := memLp_interaction P hf J
    have e2 : ∫ s, h s * interaction P J f s ∂ν = ∫ s, h s * intOut P M (interaction P J f) s ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [intOut_interaction_of_disjoint P hf hMJ] with s hs
      rw [hs]
    have e3 := integral_inner_intOut_comm P hh hPJ M
    simp only [inner_real_eq] at e3
    rw [e1, e2, ← e3]
    have : ∫ s, intOut P M h s * interaction P J f s ∂ν = ∫ s, (0 : ℝ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hM0] with s hs
      rw [hs, Pi.zero_apply, zero_mul]
    rw [this, integral_zero]
  have hL : ∫ s, h s * f s ∂ν = ∑ J : Finset (Fin N), a J := by
    have := integral_inner_eq_sum P hh hf
    simp only [inner_real_eq] at this
    exact this
  have hterm : ∀ j ∈ univ.erase i, (1 / 2 : ℝ) * ∫ x, jointDiff {j} h x *
      jointDiff {i, j} (kSum P i j f) x ∂(ν.prod ν)
      = ∑ J : Finset (Fin N), if i ∈ J ∧ j ∈ J then ((J.card : ℝ) - 1)⁻¹ * a J else 0 := by
    intro j hj
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    rw [half_integral_jointDiff_mul_pair P hij hh (memLp_kSum P hf i j)]
    refine sum_congr rfl fun J _ => ?_
    split_ifs with hJ
    · have hsub : {i, j} ⊆ J := by
        rw [insert_subset_iff, singleton_subset_iff]; exact hJ
      have h1 := integral_inner_interaction P hh (memLp_kSum P hf i j) J J
      have h2 := integral_inner_interaction P hh hf J J
      simp only [inner_real_eq, if_true] at h1 h2
      rw [← h1]
      have h3 : ∫ s, interaction P J h s * interaction P J (kSum P i j f) s ∂ν
          = ∫ s, ((J.card : ℝ) - 1)⁻¹ * (interaction P J h s * interaction P J f s) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [interaction_kSum P hij hf hsub] with s hs
        rw [hs]; ring
      rw [h3, integral_const_mul, h2]
    · rfl
  rw [hL, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_erase_ite_mem]
  by_cases hiJ : i ∈ J
  · rw [if_pos hiJ]
    by_cases hc : J.card ≤ 1
    · rw [hzero J (Or.inr hc)]; ring
    · have : (J.card : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ J.card := by exact_mod_cast (by omega : 2 ≤ J.card)
        linarith
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · rw [if_neg hiJ, hzero J (Or.inl hiJ)]

/-- `|E[(∑_i h_i) f]| ≤ 2 ∑_{i ≠ j} γ_{ij} E|R_{ij} f|` (combining (4.12), the sensitivity bound
`|∂_j h_i| ≤ γ_{ij}` and Lemma 7). -/
theorem abs_integral_sum_mul_le (h : Fin N → (Fin N → 𝒵) → ℝ) (γ : Fin N → Fin N → ℝ)
    (hh : ∀ i, MemLp (h i) 2 (dataLaw P N))
    (hc1 : ∀ i, intOut P {i} (h i) =ᵐ[dataLaw P N] 0)
    (hc2 : ∀ i, intOut P {i}ᶜ (h i) =ᵐ[dataLaw P N] 0)
    (hγ : ∀ i j, 0 ≤ γ i j)
    (hsens : ∀ i j, i ≠ j → ∀ s s' : Fin N → 𝒵, (∀ k, k ≠ j → s k = s' k) →
      |h i s - h i s'| ≤ γ i j)
    {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N)) :
    |∫ s, (∑ i, h i s) * f s ∂(dataLaw P N)|
      ≤ 2 * ∑ i, ∑ j ∈ univ.erase i,
          γ i j * ∫ x, |rieszOp P i j f x| ∂((dataLaw P N).prod (dataLaw P N)) := by
  set ν := dataLaw P N
  have e1 : ∫ s, (∑ i, h i s) * f s ∂ν = ∑ i, ∫ s, h i s * f s ∂ν := by
    simp only [sum_mul]
    exact integral_finsetSum (f := fun i s => h i s * f s) _ fun i _ => (hh i).integrable_mul hf
  rw [e1, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [integral_mul_eq_sum_jointDiff P (hh i) hf (hc1 i) (hc2 i), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  have hjd : ∀ x, |jointDiff {j} (h i) x| ≤ γ i j := by
    intro x
    rw [jointDiff_singleton]
    apply hsens i j hij
    intro k hk
    simp [pw, hk]
  have hKm : MemLp (fun x => (1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x) 2 (ν.prod ν) :=
    (memLp_jointDiff P (memLp_kSum P hf i j) _).const_mul _
  have hJm := memLp_jointDiff P (hh i) {j}
  have hprod : Integrable (fun x => jointDiff {j} (h i) x *
      ((1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x)) (ν.prod ν) := hJm.integrable_mul hKm
  have hKint : Integrable (fun x => |(1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x|)
      (ν.prod ν) := (hKm.integrable (by norm_num)).abs
  calc |(1 / 2 : ℝ) * ∫ x, jointDiff {j} (h i) x * jointDiff {i, j} (kSum P i j f) x ∂(ν.prod ν)|
      = |∫ x, jointDiff {j} (h i) x * ((1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x)
          ∂(ν.prod ν)| := by
        rw [← integral_const_mul]
        congr 2; funext x; ring
    _ ≤ ∫ x, |jointDiff {j} (h i) x * ((1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x)|
          ∂(ν.prod ν) := abs_integral_le_integral_abs
    _ ≤ ∫ x, γ i j * |(1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x| ∂(ν.prod ν) :=
        integral_mono hprod.abs (hKint.const_mul _) fun x => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hjd x) (abs_nonneg _)
    _ = γ i j * ∫ x, |(1 / 2 : ℝ) * jointDiff {i, j} (kSum P i j f) x| ∂(ν.prod ν) :=
        integral_const_mul _ _
    _ ≤ γ i j * (2 * ∫ x, |rieszOp P i j f x| ∂(ν.prod ν)) :=
        mul_le_mul_of_nonneg_left (integral_abs_jointDiff_kSum_le P hij hf) (hγ i j)
    _ = 2 * (γ i j * ∫ x, |rieszOp P i j f x| ∂(ν.prod ν)) := by ring

end

end EMA
