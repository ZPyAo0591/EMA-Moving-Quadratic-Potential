/-
`thm:dataset_memory` (appendix D, "Dataset variance and order-resolved perturbation memory").

Fixed data-independent seed: the history is a deterministic map `S ↦ w_t(S)` on the data space
`(𝒵^N, P^N)` (`dataLaw P N`), with values in a real Hilbert space `E` (paper `ℝ^d`; the paper
notes the proof holds in any real Hilbert space). "Expectation conditional on `ω`" is the integral
over `P^N` (and over `P^N ⊗ P^N` for the independent replacement copies `Z'`).

Objects (all with the paper's indexing; `q_{T,t} = weight β T t`):
* `meanHist P w t` = `w̄_t = E[w_t | ω]`; `histVar` = `V_t`; `emaVar` = `Ṽ_T`;
  `varReduction` = `∑_t q_{T,t} V_t - Ṽ_T`.
* `psiSingle P β w T i` = `Ψ_{T,i}` of `eq:dataset_memory_quantities`, with
  `d_{t,i} = w_t(S) - w_t(S_i)`, `S_i = update S i Z'_i`.
* `jointPert w I` = `d_{t,I} = ∑_{K ⊆ I} (-1)^{|K|} w_t(S^K)`; `jointPsi` = `Ψ_{T,I}` of
  `eq:joint_perturbation_potential` (factor `2^{1-|I|}`, integer exponent).
* `interMass P β w T J` = `D_J = ∑_t q_{T,t} E‖v_{t,J} - ṽ_{T,J}‖²`, with `v_{t,J}` =
  `interaction P J (w t)` (`eq:interaction_components`).
-/
import EMA.Auxiliary.Hoeffding
import EMA.Generalization.PotentialStability

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-! ### Subset-lattice bookkeeping for `Ψ_I = ∑_{J ⊇ I} D_J` -/

section Combinatorics

variable {α : Type*} [DecidableEq α] [Fintype α]

lemma sum_ite_subset_eq_powerset (J : Finset α) (h : Finset α → ℝ) :
    ∑ I : Finset α, (if I ⊆ J then h I else 0) = ∑ I ∈ J.powerset, h I := by
  rw [← sum_filter]
  exact sum_congr (by ext I; simp) fun _ _ => rfl

/-- `∑_i ∑_{J ∋ i} D_J = ∑_J |J| D_J`. -/
lemma sum_singleton_supsets (D : Finset α → ℝ) :
    ∑ i : α, ∑ J ∈ univ.filter (fun J : Finset α => {i} ⊆ J), D J
      = ∑ J : Finset α, (J.card : ℝ) * D J := by
  simp_rw [sum_filter, singleton_subset_iff]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (univ.filter fun i : α => i ∈ J) = J := by ext i; simp
  rw [this]

/-- Bounds `∑_{J ≠ ∅} D_J ≤ ∑_J |J| D_J ≤ k ∑_{J ≠ ∅} D_J` when `D ≥ 0` and `D_J = 0` for `|J| > k`. -/
lemma sum_card_bounds (D : Finset α → ℝ) (hD : ∀ J, 0 ≤ D J) (k : ℕ)
    (hk : ∀ J : Finset α, k < J.card → D J = 0) :
    ∑ J : Finset α, D J - D ∅ ≤ ∑ J : Finset α, (J.card : ℝ) * D J ∧
    ∑ J : Finset α, (J.card : ℝ) * D J ≤ k * (∑ J : Finset α, D J - D ∅) := by
  have hsplit : ∑ J : Finset α, D J - D ∅ = ∑ J : Finset α, (if J = ∅ then 0 else D J) := by
    rw [← sum_erase_add _ _ (mem_univ (∅ : Finset α)), add_sub_cancel_right,
      ← sum_erase_add _ _ (mem_univ (∅ : Finset α)), if_pos rfl, add_zero]
    exact sum_congr rfl fun J hJ => by rw [if_neg (ne_of_mem_erase hJ)]
  rw [hsplit, mul_sum]
  constructor
  · refine sum_le_sum fun J _ => ?_
    split_ifs with h
    · subst h; simp
    · have : (1 : ℝ) ≤ J.card := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h' => h (card_eq_zero.mp h'))
      nlinarith [hD J]
  · refine sum_le_sum fun J _ => ?_
    split_ifs with h
    · subst h; simp
    · rcases le_or_gt J.card k with hJ | hJ
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (hD J)
      · rw [hk J hJ]; simp

/-- Order-resolved inversion: `∑_{|I| ≥ j} (-1)^{|I|-j} C(|I|,j) ∑_{J ⊇ I} D_J = ∑_{|J| = j} D_J`. -/
lemma sum_order_inversion (D : Finset α → ℝ) (j : ℕ) :
    ∑ I ∈ univ.filter (fun I : Finset α => j ≤ I.card),
        (-1 : ℝ) ^ (I.card - j) * (I.card.choose j : ℝ) *
          ∑ J ∈ univ.filter (fun J : Finset α => I ⊆ J), D J
      = ∑ J ∈ univ.filter (fun J : Finset α => J.card = j), D J := by
  set g : ℕ → ℝ := fun k => if j ≤ k then (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) else 0 with hg
  calc _ = ∑ I : Finset α, ∑ J : Finset α, (if I ⊆ J then g I.card * D J else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun I _ => ?_
        have hgI : g I.card = if j ≤ I.card then (-1 : ℝ) ^ (I.card - j) * (I.card.choose j : ℝ)
            else 0 := rfl
        rw [sum_filter]
        split_ifs with h
        · rw [mul_sum]
          refine sum_congr rfl fun J _ => ?_
          rw [hgI, if_pos h]
          split_ifs <;> ring
        · refine (sum_eq_zero fun J _ => ?_).symm
          rw [hgI, if_neg h]
          split_ifs <;> ring
    _ = ∑ J : Finset α, D J * ∑ I ∈ J.powerset, g I.card := by
        rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [mul_sum, ← sum_ite_subset_eq_powerset]
        refine sum_congr rfl fun I _ => ?_
        split_ifs <;> ring
    _ = ∑ J : Finset α, D J * (if J.card = j then 1 else 0) := by
        refine sum_congr rfl fun J _ => ?_
        rw [sum_powerset_apply_card]
        simp_rw [nsmul_eq_mul]
        rw [sum_choose_inversion]
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun J _ => ?_
        split_ifs <;> simp

/-- Truncated alternating sums: `∑_{1 ≤ |I| ≤ p} (-1)^{|I|+1} ∑_{J ⊇ I} D_J
= ∑_{J ≠ ∅} D_J - (-1)^p ∑_{|J| > p} C(|J|-1,p) D_J`. -/
lemma sum_truncated_inversion (D : Finset α → ℝ) (p : ℕ) :
    ∑ I ∈ univ.filter (fun I : Finset α => 1 ≤ I.card ∧ I.card ≤ p),
        (-1 : ℝ) ^ (I.card + 1) * ∑ J ∈ univ.filter (fun J : Finset α => I ⊆ J), D J
      = (∑ J : Finset α, D J - D ∅)
        - (-1) ^ p * ∑ J ∈ univ.filter (fun J : Finset α => p < J.card),
            ((J.card - 1).choose p : ℝ) * D J := by
  set g : ℕ → ℝ := fun k => if 1 ≤ k ∧ k ≤ p then (-1 : ℝ) ^ (k + 1) else 0 with hg
  have hDe : ∑ J : Finset α, D J - D ∅ = ∑ J : Finset α, (if J = ∅ then 0 else D J) := by
    rw [← sum_erase_add _ _ (mem_univ (∅ : Finset α)), add_sub_cancel_right,
      ← sum_erase_add _ _ (mem_univ (∅ : Finset α)), if_pos rfl, add_zero]
    exact sum_congr rfl fun J hJ => by rw [if_neg (ne_of_mem_erase hJ)]
  calc _ = ∑ I : Finset α, ∑ J : Finset α, (if I ⊆ J then g I.card * D J else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun I _ => ?_
        have hgI : g I.card = if 1 ≤ I.card ∧ I.card ≤ p then (-1 : ℝ) ^ (I.card + 1) else 0 :=
          rfl
        rw [sum_filter]
        split_ifs with h
        · rw [mul_sum]
          refine sum_congr rfl fun J _ => ?_
          rw [hgI, if_pos h]
          split_ifs <;> ring
        · refine (sum_eq_zero fun J _ => ?_).symm
          rw [hgI, if_neg h]
          split_ifs <;> ring
    _ = ∑ J : Finset α, D J * ∑ I ∈ J.powerset, g I.card := by
        rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [mul_sum, ← sum_ite_subset_eq_powerset]
        refine sum_congr rfl fun I _ => ?_
        split_ifs <;> ring
    _ = ∑ J : Finset α, ((if J = ∅ then 0 else D J)
          - (-1) ^ p * (if p < J.card then ((J.card - 1).choose p : ℝ) * D J else 0)) := by
        refine sum_congr rfl fun J _ => ?_
        rw [sum_powerset_apply_card]
        simp_rw [nsmul_eq_mul]
        by_cases hJ : J = ∅
        · subst hJ; simp [hg]
        · have h1 : 1 ≤ J.card := Nat.one_le_iff_ne_zero.mpr fun h => hJ (card_eq_zero.mp h)
          rw [sum_choose_truncated h1, if_neg hJ]
          split_ifs with hp
          · ring
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, hDe, sum_filter]

end Combinatorics

/-! ### Definitions -/

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `w̄_t = E[w_t | ω]`. -/
def meanHist (P : Measure 𝒵) (w : ℕ → (Fin N → 𝒵) → E) (t : ℕ) : E :=
  ∫ S, w t S ∂(dataLaw P N)

/-- `V_t = E[‖w_t - w̄_t‖² | ω]`. -/
def histVar (P : Measure 𝒵) (w : ℕ → (Fin N → 𝒵) → E) (t : ℕ) : ℝ :=
  ∫ S, ‖w t S - meanHist P w t‖ ^ 2 ∂(dataLaw P N)

/-- `Ṽ_T = E[‖w̃_T - E[w̃_T | ω]‖² | ω]`. -/
def emaVar (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T : ℕ) : ℝ :=
  ∫ S, ‖ema β (fun t => w t S) T - ∫ S', ema β (fun t => w t S') T ∂(dataLaw P N)‖ ^ 2
    ∂(dataLaw P N)

/-- The historical reduction in conditional dataset variance `∑_t q_{T,t} V_t - Ṽ_T`. -/
def varReduction (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * histVar P w t - emaVar P β w T

/-- `Ψ_{T,i}` (`eq:dataset_memory_quantities`): `d_{t,i} = w_t(S) - w_t(S_i)` on `P^N ⊗ P^N`. -/
def psiSingle (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T : ℕ) (i : Fin N) : ℝ :=
  (1 - β) * ∑ t ∈ range T, β ^ (T - t) *
    ∫ x, psiPot (fun s => w s x.1 - w s (Function.update x.1 i (x.2 i))) t
      (ema β (fun s => w s x.1 - w s (Function.update x.1 i (x.2 i))) t)
      ∂((dataLaw P N).prod (dataLaw P N))

/-- Joint perturbation `d_{t,I} = ∑_{K ⊆ I} (-1)^{|K|} w_t(S^K)`. -/
def jointPert (w : ℕ → (Fin N → 𝒵) → E) (I : Finset (Fin N))
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) (t : ℕ) : E :=
  jointDiff I (w t) x

/-- `Ψ_{T,I} = 2^{1-|I|}(1-β) ∑_{t<T} β^{T-t} E[ψ_{t,I}(d̃_{t,I}) | ω]`
(`eq:joint_perturbation_potential`). -/
def jointPsi (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T : ℕ)
    (I : Finset (Fin N)) : ℝ :=
  (2 : ℝ) ^ ((1 : ℤ) - I.card) * ((1 - β) * ∑ t ∈ range T, β ^ (T - t) *
    ∫ x, psiPot (jointPert w I x) t (ema β (jointPert w I x) t)
      ∂((dataLaw P N).prod (dataLaw P N)))

/-- `D_J = ∑_t q_{T,t} E‖v_{t,J} - ṽ_{T,J}‖²` with `ṽ_{T,J} = ∑_t q_{T,t} v_{t,J}`. -/
def interMass (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T : ℕ)
    (J : Finset (Fin N)) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * ∫ S, ‖interaction P J (w t) S
    - ∑ s ∈ range (T + 1), weight β T s • interaction P J (w s) S‖ ^ 2 ∂(dataLaw P N)

/-- Truncated alternating sum `∑_{1 ≤ |I| ≤ p} (-1)^{|I|+1} Ψ_{T,I}`. -/
def truncatedPsi (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T p : ℕ) : ℝ :=
  ∑ I ∈ univ.filter (fun I : Finset (Fin N) => 1 ≤ I.card ∧ I.card ≤ p),
    (-1 : ℝ) ^ (I.card + 1) * jointPsi P β w T I

/-- Bonferroni remainder `∑_{|J| > p} C(|J|-1,p) D_J`. -/
def truncationRem (P : Measure 𝒵) (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (T p : ℕ) : ℝ :=
  ∑ J ∈ univ.filter (fun J : Finset (Fin N) => p < J.card),
    ((J.card - 1).choose p : ℝ) * interMass P β w T J

/-! ### Pathwise identities -/

section Pathwise

variable {Ω : Type*}

/-- `X_t = w_t - w̃_T` as a function of the data. -/
def centred (β : ℝ) (w : ℕ → Ω → E) (T t : ℕ) (S : Ω) : E := w t S - ema β (fun s => w s S) T

omit [CompleteSpace E] in
lemma jointPert_sub_ema (β : ℝ) (w : ℕ → (Fin N → 𝒵) → E) (I : Finset (Fin N))
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) (T t : ℕ) :
    jointPert w I x t - ema β (jointPert w I x) T = jointDiff I (centred β w T t) x := by
  simp only [jointPert, jointDiff, centred, ema_eq_weighted, smul_sum, smul_sub]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun K _ => ?_
  congr 1
  exact sum_congr rfl fun s _ => smul_comm _ _ _

omit [CompleteSpace E] in
lemma psiPot_eq_phi (d : ℕ → E) (t : ℕ) (z : E) :
    psiPot d t z = phi (ContinuousLinearMap.id ℝ E) d t z := by
  rw [phi, quadPot_id, psiPot]

end Pathwise

/-! ### Expectations -/

section Expect

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `(1-β) ∑_{t<T} β^{T-t} E ψ_t(d̃_t) = ½ ∑_t q_{T,t} E‖d_t - d̃_T‖²` (`eq:compression_potential`
in expectation). -/
lemma integral_psi_sum (β : ℝ) (d : Ω → ℕ → E) (T : ℕ)
    (hd : ∀ t ≤ T, MemLp (fun ω => d ω t) 2 μ) :
    (1 - β) * ∑ t ∈ range T, β ^ (T - t) * ∫ ω, psiPot (d ω) t (ema β (d ω) t) ∂μ
      = (1 / 2) * ∑ t ∈ range (T + 1), weight β T t *
          ∫ ω, ‖d ω t - ema β (d ω) T‖ ^ 2 ∂μ := by
  have hψ : ∀ t ∈ range T, Integrable (fun ω => psiPot (d ω) t (ema β (d ω) t)) μ := by
    intro t ht
    have ht' := mem_range.mp ht
    have h1 : MemLp (fun ω => ema β (d ω) t - d ω (t + 1)) 2 μ :=
      (memLp_ema_fun β fun s hs => hd s (by omega)).sub (hd (t + 1) (by omega))
    simp only [psiPot]
    exact (integrable_norm_sq_of_memLp h1).const_mul _
  have hn : ∀ t ∈ range (T + 1), Integrable (fun ω => ‖d ω t - ema β (d ω) T‖ ^ 2) μ := by
    intro t ht
    exact integrable_norm_sq_of_memLp
      ((hd t (Nat.lt_succ_iff.mp (mem_range.mp ht))).sub (memLp_ema_fun β hd))
  have e1 : ∫ ω, (1 - β) * ∑ t ∈ range T, β ^ (T - t) * psiPot (d ω) t (ema β (d ω) t) ∂μ
      = (1 - β) * ∑ t ∈ range T, β ^ (T - t) * ∫ ω, psiPot (d ω) t (ema β (d ω) t) ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun t ht => (hψ t ht).const_mul _]
    simp_rw [integral_const_mul]
  have e2 : ∫ ω, (1 / 2) * ∑ t ∈ range (T + 1), weight β T t * ‖d ω t - ema β (d ω) T‖ ^ 2 ∂μ
      = (1 / 2) * ∑ t ∈ range (T + 1), weight β T t *
          ∫ ω, ‖d ω t - ema β (d ω) T‖ ^ 2 ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun t ht => (hn t ht).const_mul _]
    simp_rw [integral_const_mul]
  rw [← e1, ← e2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← histMin_eq, histMin_closed_form]
  simp_rw [psiPot_eq_phi]

end Expect

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

section Main

variable {β : ℝ} {w : ℕ → (Fin N → 𝒵) → E} {T : ℕ}

lemma memLp_emaOut (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    MemLp (fun S => ema β (fun t => w t S) T) 2 (dataLaw P N) :=
  memLp_ema_fun (d := fun S t => w t S) β hw

lemma memLp_centred (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) {t : ℕ} (ht : t ≤ T) :
    MemLp (centred β w T t) 2 (dataLaw P N) :=
  (hw t ht).sub (memLp_emaOut P β hw)

lemma integral_emaOut (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    ∫ S, ema β (fun t => w t S) T ∂(dataLaw P N) = ema β (meanHist P w) T := by
  simp_rw [ema_eq_weighted]
  rw [integral_finsetSum (μ := dataLaw P N) (range (T + 1)) (f := fun t S => weight β T t • w t S)
    fun t ht => ((hw t (Nat.lt_succ_iff.mp (mem_range.mp ht))).integrable (by norm_num)).smul _]
  exact sum_congr rfl fun t _ => integral_smul _ _

lemma integral_centred (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) {t : ℕ} (ht : t ≤ T) :
    ∫ S, centred β w T t S ∂(dataLaw P N) = meanHist P w t - ema β (meanHist P w) T := by
  simp only [centred]
  rw [integral_sub ((hw t ht).integrable (by norm_num))
    ((memLp_emaOut P β hw).integrable (by norm_num)), integral_emaOut P β hw]
  rfl

/-- `v_J(X_t) = v_{t,J} - ṽ_{T,J}` a.e. -/
lemma interaction_centred_ae (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N))
    (J : Finset (Fin N)) {t : ℕ} (ht : t ≤ T) :
    interaction P J (centred β w T t) =ᵐ[dataLaw P N] fun S => interaction P J (w t) S
      - ∑ s ∈ range (T + 1), weight β T s • interaction P J (w s) S := by
  have hint : ∀ s ∈ range (T + 1), Integrable (w s) (dataLaw P N) := fun s hs =>
    (hw s (Nat.lt_succ_iff.mp (mem_range.mp hs))).integrable (by norm_num)
  have hX : centred β w T t = fun S => w t S - (fun S => ∑ s ∈ range (T + 1),
      weight β T s • w s S) S := by
    funext S; simp only [centred, ema_eq_weighted]
  have hsum : Integrable (fun S => ∑ s ∈ range (T + 1), weight β T s • w s S) (dataLaw P N) :=
    integrable_finsetSum _ fun s hs => (hint s hs).smul _
  rw [hX]
  filter_upwards [interaction_sub_ae P ((hw t ht).integrable (by norm_num)) hsum J,
    interaction_finsum_ae P (range (T + 1)) (weight β T) hint J] with S h1 h2
  rw [h1, h2]

lemma interMass_eq (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) (J : Finset (Fin N)) :
    interMass P β w T J = ∑ t ∈ range (T + 1), weight β T t *
      ∫ S, ‖interaction P J (centred β w T t) S‖ ^ 2 ∂(dataLaw P N) := by
  refine sum_congr rfl fun t ht => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [interaction_centred_ae P β hw J (Nat.lt_succ_iff.mp (mem_range.mp ht))] with S h
  rw [h]

lemma interMass_nonneg (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (J : Finset (Fin N)) :
    0 ≤ interMass P β w T J :=
  sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 T t)
    (integral_nonneg fun _ => sq_nonneg _)

/-- First line of `eq:joint_replacement_identity` (via `eq:compression_potential`):
`Ψ_{T,I} = 2^{1-|I|} · ½ ∑_t q_{T,t} E‖Δ_I(w_t - w̃_T)‖²`. -/
lemma jointPsi_eq_integral (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N))
    (I : Finset (Fin N)) :
    jointPsi P β w T I = (2 : ℝ) ^ ((1 : ℤ) - I.card) * ((1 / 2) * ∑ t ∈ range (T + 1),
      weight β T t * ∫ x, ‖jointDiff I (centred β w T t) x‖ ^ 2
        ∂((dataLaw P N).prod (dataLaw P N))) := by
  have hd : ∀ t ≤ T, MemLp (fun x => jointPert w I x t) 2 ((dataLaw P N).prod (dataLaw P N)) :=
    fun t ht => memLp_jointDiff P (hw t ht) I
  unfold jointPsi
  rw [integral_psi_sum β (fun x => jointPert w I x) T hd]
  beta_reduce
  simp_rw [jointPert_sub_ema]

/-- `eq:joint_replacement_identity`: `Ψ_{T,I} = ∑_{J ⊇ I} D_J`. -/
theorem jointPsi_eq (β : ℝ) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) (I : Finset (Fin N)) :
    jointPsi P β w T I = ∑ J ∈ univ.filter (fun J : Finset (Fin N) => I ⊆ J),
      interMass P β w T J := by
  have hd : ∀ t ≤ T, MemLp (fun x => jointPert w I x t) 2 ((dataLaw P N).prod (dataLaw P N)) :=
    fun t ht => memLp_jointDiff P (hw t ht) I
  unfold jointPsi
  rw [integral_psi_sum β (fun x => jointPert w I x) T hd]
  beta_reduce
  set F := univ.filter (fun J : Finset (Fin N) => I ⊆ J) with hF
  have he : ∀ t ∈ range (T + 1), weight β T t * ∫ x, ‖jointPert w I x t
      - ema β (jointPert w I x) T‖ ^ 2 ∂((dataLaw P N).prod (dataLaw P N))
      = 2 ^ I.card * ∑ J ∈ F, weight β T t *
          ∫ S, ‖interaction P J (centred β w T t) S‖ ^ 2 ∂(dataLaw P N) := by
    intro t ht
    simp_rw [jointPert_sub_ema]
    rw [integral_norm_jointDiff P (memLp_centred P β hw (Nat.lt_succ_iff.mp (mem_range.mp ht))) I,
      mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun J _ => by ring
  rw [sum_congr rfl he, ← mul_sum, sum_comm]
  simp_rw [← interMass_eq P β hw]
  rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  field_simp

omit [CompleteSpace E] in
/-- For `I = {i}`, `eq:joint_perturbation_potential` agrees with `eq:dataset_memory_quantities`. -/
lemma psiSingle_eq_jointPsi (β : ℝ) (i : Fin N) :
    psiSingle P β w T i = jointPsi P β w T {i} := by
  have hd : ∀ x : (Fin N → 𝒵) × (Fin N → 𝒵), jointPert w {i} x
      = fun s => w s x.1 - w s (Function.update x.1 i (x.2 i)) := by
    intro x; funext s
    simp only [jointPert, jointDiff]
    rw [← insert_empty, sum_powerset_insert (notMem_empty i), powerset_empty, sum_singleton,
      sum_singleton, insert_empty, pw_empty, pw_singleton]
    simp [sub_eq_add_neg]
  unfold jointPsi psiSingle
  simp_rw [hd]
  simp

/-- `∫‖X - E X‖² = ∫‖X‖² - ‖E X‖²` on a probability space. -/
lemma integral_norm_sub_mean_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → E} (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  set m := ∫ ω, X ω ∂μ with hm
  have hXi : Integrable X μ := hX.integrable (by norm_num)
  have h1 := integrable_norm_sq_of_memLp hX
  have h2 : Integrable (fun ω => ⟪m, X ω⟫) μ := hXi.const_inner m
  have hpt : (fun ω => ‖X ω - m‖ ^ 2) = fun ω => (‖X ω‖ ^ 2 - 2 * ⟪m, X ω⟫) + ‖m‖ ^ 2 := by
    funext ω; rw [norm_sub_sq_real, real_inner_comm]
  rw [hpt, integral_add (f := fun ω => ‖X ω‖ ^ 2 - 2 * ⟪m, X ω⟫) (g := fun _ => ‖m‖ ^ 2)
    (h1.sub (h2.const_mul 2)) (integrable_const _),
    integral_sub (f := fun ω => ‖X ω‖ ^ 2) (g := fun ω => 2 * ⟪m, X ω⟫) h1 (h2.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_inner hXi m, ← hm, real_inner_self_eq_norm_sq]
  ring

/-- `∑_J D_J = ∑_t q_{T,t} E‖w_t - w̃_T‖²` (complete orthogonal decomposition). -/
lemma sum_interMass (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    ∑ J : Finset (Fin N), interMass P β w T J
      = ∑ t ∈ range (T + 1), weight β T t * ∫ S, ‖centred β w T t S‖ ^ 2 ∂(dataLaw P N) := by
  have hX : ∀ t ∈ range (T + 1), MemLp (centred β w T t) 2 (dataLaw P N) := fun t ht =>
    memLp_centred P β hw (Nat.lt_succ_iff.mp (mem_range.mp ht))
  have hsq : ∀ t ∈ range (T + 1), ∫ S, ‖centred β w T t S‖ ^ 2 ∂(dataLaw P N)
      = ∑ J : Finset (Fin N), ∫ S, ‖interaction P J (centred β w T t) S‖ ^ 2 ∂(dataLaw P N) := by
    intro t ht
    have h := integral_inner_intOut_self P (hX t ht) ∅
    rw [compl_empty, powerset_univ, intOut_empty] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun S => (real_inner_self_eq_norm_sq _).symm)
  have e : ∑ t ∈ range (T + 1), weight β T t * ∫ S, ‖centred β w T t S‖ ^ 2 ∂(dataLaw P N)
      = ∑ t ∈ range (T + 1), weight β T t * ∑ J : Finset (Fin N),
          ∫ S, ‖interaction P J (centred β w T t) S‖ ^ 2 ∂(dataLaw P N) :=
    sum_congr rfl fun t ht => by rw [hsq t ht]
  rw [e]
  simp_rw [interMass_eq P β hw, mul_sum]
  exact sum_comm

/-- `D_∅ = ∑_t q_{T,t} ‖E(w_t - w̃_T)‖²`. -/
lemma interMass_empty (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    interMass P β w T ∅
      = ∑ t ∈ range (T + 1), weight β T t * ‖∫ S, centred β w T t S ∂(dataLaw P N)‖ ^ 2 := by
  rw [interMass_eq P β hw]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [interaction_empty]
  rw [integral_const, probReal_univ, one_smul]

/-- `2 E c_T = ∑_J D_J`. -/
lemma two_integral_histMin (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    2 * ∫ S, histMin β (fun t => w t S) T ∂(dataLaw P N)
      = ∑ J : Finset (Fin N), interMass P β w T J := by
  have hX : ∀ t ∈ range (T + 1), MemLp (centred β w T t) 2 (dataLaw P N) := fun t ht =>
    memLp_centred P β hw (Nat.lt_succ_iff.mp (mem_range.mp ht))
  have hpt : (fun S => histMin β (fun t => w t S) T)
      = fun S => (1 / 2) * ∑ t ∈ range (T + 1), weight β T t * ‖centred β w T t S‖ ^ 2 := by
    funext S; rw [histMin_eq]; rfl
  rw [hpt, integral_const_mul, integral_finsetSum _ fun t ht =>
    (integrable_norm_sq_of_memLp (hX t ht)).const_mul _, sum_interMass P hw]
  simp_rw [integral_const_mul]
  ring

/-- `2 c_T(w̄) = D_∅`. -/
lemma two_histMin_mean (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    2 * histMin β (meanHist P w) T = interMass P β w T ∅ := by
  rw [interMass_empty P hw, histMin_eq]
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [integral_centred P β hw (Nat.lt_succ_iff.mp (mem_range.mp ht))]

/-- `∑_t q_{T,t} V_t - Ṽ_T = ∑_t q_{T,t} (E‖X_t‖² - ‖E X_t‖²)`. -/
lemma varReduction_eq (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    varReduction P β w T = ∑ t ∈ range (T + 1), weight β T t *
      (∫ S, ‖centred β w T t S‖ ^ 2 ∂(dataLaw P N)
        - ‖∫ S, centred β w T t S ∂(dataLaw P N)‖ ^ 2) := by
  have hmem : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hY : ∀ t ∈ range (T + 1), MemLp (fun S => w t S - meanHist P w t) 2 (dataLaw P N) :=
    fun t ht => (hw t (hmem t ht)).sub (memLp_const _)
  have hYe : MemLp (fun S => ema β (fun t => w t S) T - ema β (meanHist P w) T) 2 (dataLaw P N) :=
    (memLp_emaOut P β hw).sub (memLp_const _)
  have hC : ∀ t ∈ range (T + 1), MemLp (fun S => centred β w T t S
      - ∫ S', centred β w T t S' ∂(dataLaw P N)) 2 (dataLaw P N) := fun t ht =>
    (memLp_centred P β hw (hmem t ht)).sub (memLp_const _)
  -- pathwise identity
  have hpt : ∀ S, ∑ t ∈ range (T + 1), weight β T t * ‖w t S - meanHist P w t‖ ^ 2
      - ‖ema β (fun t => w t S) T - ema β (meanHist P w) T‖ ^ 2
      = ∑ t ∈ range (T + 1), weight β T t *
          ‖centred β w T t S - ∫ S', centred β w T t S' ∂(dataLaw P N)‖ ^ 2 := by
    intro S
    have h1 := two_histMin_endpoint β (fun t => w t S - meanHist P w t) T
    rw [histMin_eq, ema_sub] at h1
    rw [← h1]
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [integral_centred P β hw (hmem t ht)]
    congr 2
    simp only [centred]
    abel
  unfold varReduction histVar emaVar
  rw [integral_emaOut P β hw]
  have e1 : ∑ t ∈ range (T + 1), weight β T t * ∫ S, ‖w t S - meanHist P w t‖ ^ 2 ∂(dataLaw P N)
      - ∫ S, ‖ema β (fun t => w t S) T - ema β (meanHist P w) T‖ ^ 2 ∂(dataLaw P N)
      = ∫ S, (∑ t ∈ range (T + 1), weight β T t * ‖w t S - meanHist P w t‖ ^ 2
          - ‖ema β (fun t => w t S) T - ema β (meanHist P w) T‖ ^ 2) ∂(dataLaw P N) := by
    rw [integral_sub (integrable_finsetSum _ fun t ht =>
      (integrable_norm_sq_of_memLp (hY t ht)).const_mul _) (integrable_norm_sq_of_memLp hYe),
      integral_finsetSum _ fun t ht => (integrable_norm_sq_of_memLp (hY t ht)).const_mul _]
    simp_rw [integral_const_mul]
  rw [e1]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun t ht => (integrable_norm_sq_of_memLp (hC t ht)).const_mul _]
  refine sum_congr rfl fun t ht => ?_
  rw [integral_const_mul, integral_norm_sub_mean_sq (memLp_centred P β hw (hmem t ht))]

/-- `∑_t q_{T,t} V_t - Ṽ_T = ∑_{J ≠ ∅} D_J`. -/
lemma varReduction_eq_sum (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    varReduction P β w T = ∑ J : Finset (Fin N), interMass P β w T J - interMass P β w T ∅ := by
  rw [varReduction_eq P hw, sum_interMass P hw, interMass_empty P hw, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => mul_sub _ _ _

/-- **`thm:dataset_memory`** (all clauses except the optimality examples, which are in
`EMA.Generalization.DatasetSharpness`, and the order-`k` improvement `dataset_memory_order`).

Fixed data-independent seed; data `S ∼ P^N` with independent coordinates; history
`w : ℕ → 𝒵^N → E` square integrable for `t ≤ T`; `0 ≤ β ≤ 1` (paper `0 < β < 1`).
1. `eq:dataset_memory`: `N⁻¹ ∑_i Ψ_{T,i} ≤ ∑_t q_{T,t} V_t - Ṽ_T = 2(E[c_T|ω] - c_T(w̄)) ≤ ∑_i Ψ_{T,i}`.
2. `D_J ≥ 0` and `Ψ_{T,I} = ∑_{J ⊇ I} D_J` for every `I` (paper: `I ≠ ∅`).
3. `eq:interaction_inversion`: `∑_{|J|=j} D_J = ∑_{|I| ≥ j} (-1)^{|I|-j} C(|I|,j) Ψ_{T,I}` (every
   `j`, paper `1 ≤ j ≤ N`) and `∑_t q_{T,t} V_t - Ṽ_T = ∑_{I ≠ ∅} (-1)^{|I|+1} Ψ_{T,I}`.
4. Truncations (every `p`, paper `1 ≤ p ≤ N`): `∑_{1≤|I|≤p} (-1)^{|I|+1} Ψ_{T,I}
   = (∑_t q V_t - Ṽ_T) - (-1)^p R_p` with `R_p = ∑_{|J|>p} C(|J|-1,p) D_J ≥ 0`; hence the absolute
   remainder is `R_p`, the truncation is an upper bound for odd `p` and a lower bound for even
   `p`, and equality holds iff `D_J = 0` for every `|J| > p`. -/
theorem dataset_memory (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    ((N : ℝ)⁻¹ * ∑ i, psiSingle P β w T i ≤ varReduction P β w T ∧
      varReduction P β w T
        = 2 * (∫ S, histMin β (fun t => w t S) T ∂(dataLaw P N) - histMin β (meanHist P w) T) ∧
      varReduction P β w T ≤ ∑ i, psiSingle P β w T i) ∧
    (∀ J, 0 ≤ interMass P β w T J) ∧
    (∀ I : Finset (Fin N), jointPsi P β w T I
      = ∑ J ∈ univ.filter (fun J : Finset (Fin N) => I ⊆ J), interMass P β w T J) ∧
    (∀ j : ℕ, ∑ J ∈ univ.filter (fun J : Finset (Fin N) => J.card = j), interMass P β w T J
      = ∑ I ∈ univ.filter (fun I : Finset (Fin N) => j ≤ I.card),
          (-1 : ℝ) ^ (I.card - j) * (I.card.choose j : ℝ) * jointPsi P β w T I) ∧
    varReduction P β w T
      = ∑ I ∈ univ.filter (fun I : Finset (Fin N) => I ≠ ∅),
          (-1 : ℝ) ^ (I.card + 1) * jointPsi P β w T I ∧
    (∀ p : ℕ,
      truncatedPsi P β w T p = varReduction P β w T - (-1) ^ p * truncationRem P β w T p ∧
      0 ≤ truncationRem P β w T p ∧
      |truncatedPsi P β w T p - varReduction P β w T| = truncationRem P β w T p ∧
      (Odd p → varReduction P β w T ≤ truncatedPsi P β w T p) ∧
      (Even p → truncatedPsi P β w T p ≤ varReduction P β w T) ∧
      (truncatedPsi P β w T p = varReduction P β w T ↔
        ∀ J : Finset (Fin N), p < J.card → interMass P β w T J = 0)) := by
  have hD : ∀ J, 0 ≤ interMass P β w T J := interMass_nonneg P hβ0 hβ1
  have hΨ := jointPsi_eq P β hw
  have hVR := varReduction_eq_sum P (β := β) hw
  have hsingle : ∑ i, psiSingle P β w T i
      = ∑ J : Finset (Fin N), (J.card : ℝ) * interMass P β w T J := by
    simp_rw [psiSingle_eq_jointPsi, hΨ]
    exact sum_singleton_supsets _
  have hcard : ∀ J : Finset (Fin N), N < J.card → interMass P β w T J = 0 := fun J hJ => by
    have := card_le_univ J; simp at this; omega
  obtain ⟨hlow, hup⟩ := sum_card_bounds _ hD N hcard
  have hVR0 : 0 ≤ varReduction P β w T := by
    rw [hVR, ← sum_erase_add _ _ (mem_univ (∅ : Finset (Fin N))), add_sub_cancel_right]
    exact sum_nonneg fun J _ => hD J
  -- truncation identity
  have htrunc : ∀ p, truncatedPsi P β w T p
      = varReduction P β w T - (-1) ^ p * truncationRem P β w T p := by
    intro p
    unfold truncatedPsi truncationRem
    simp_rw [hΨ]
    rw [sum_truncated_inversion _ p, hVR]
  have hR0 : ∀ p, 0 ≤ truncationRem P β w T p := fun p =>
    sum_nonneg fun J _ => mul_nonneg (Nat.cast_nonneg _) (hD J)
  refine ⟨⟨?_, ?_, ?_⟩, hD, hΨ, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simpa using hVR0
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [hsingle, inv_mul_le_iff₀ hNr, hVR]
      exact hup
  · rw [hVR, ← two_integral_histMin P hw, ← two_histMin_mean P hw]; ring
  · rw [hsingle, hVR]; exact hlow
  · intro j
    simp_rw [hΨ]
    exact (sum_order_inversion _ j).symm
  · have h := htrunc N
    have hR : truncationRem P β w T N = 0 := by
      unfold truncationRem
      refine sum_eq_zero fun J hJ => ?_
      rw [hcard J (mem_filter.mp hJ).2, mul_zero]
    rw [hR, mul_zero, sub_zero] at h
    rw [← h]
    unfold truncatedPsi
    refine sum_congr ?_ fun _ _ => rfl
    ext I
    simp only [mem_filter, mem_univ, true_and]
    have hle : I.card ≤ N := by have := card_le_univ I; simpa using this
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, hle⟩⟩
  · intro p
    refine ⟨htrunc p, hR0 p, ?_, ?_, ?_, ?_⟩
    · rw [htrunc p, sub_sub_cancel_left, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (hR0 p)]
    · intro hp; rw [htrunc p, hp.neg_one_pow]; linarith [hR0 p]
    · intro hp; rw [htrunc p, hp.neg_one_pow]; linarith [hR0 p]
    · rw [htrunc p]
      constructor
      · intro h J hJ
        have hR : truncationRem P β w T p = 0 := by
          have : (-1 : ℝ) ^ p * truncationRem P β w T p = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' (pow_ne_zero _ (by norm_num))
          · exact h'
        unfold truncationRem at hR
        have := (sum_eq_zero_iff_of_nonneg fun J _ =>
          mul_nonneg (Nat.cast_nonneg _) (hD J)).mp hR J (by simp [hJ])
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' (by
            have : 0 < (J.card - 1).choose p := Nat.choose_pos (by omega)
            exact_mod_cast this.ne')
        · exact h'
      · intro h
        have hR : truncationRem P β w T p = 0 :=
          sum_eq_zero fun J hJ => by rw [h J (mem_filter.mp hJ).2, mul_zero]
        rw [hR, mul_zero, sub_zero]

/-- Order-`k` improvement of `eq:dataset_memory`: if every iterate `w_t`, `t ≤ T`, is a sum of
square-integrable functions each depending on at most `k` data coordinates (`1 ≤ k`), then
`k⁻¹ ∑_i Ψ_{T,i} ≤ ∑_t q_{T,t} V_t - Ṽ_T`. -/
theorem dataset_memory_order (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) {k : ℕ} (hk : 1 ≤ k)
    (hrep : ∀ t ≤ T, ∃ f : Finset (Fin N) → (Fin N → 𝒵) → E,
      (∀ A, MemLp (f A) 2 (dataLaw P N)) ∧
      (∀ A, ∀ s s' : Fin N → 𝒵, (∀ j ∈ A, s j = s' j) → f A s = f A s') ∧
      ∀ S, w t S = ∑ A ∈ univ.filter (fun A : Finset (Fin N) => A.card ≤ k), f A S) :
    (k : ℝ)⁻¹ * ∑ i, psiSingle P β w T i ≤ varReduction P β w T := by
  have hD : ∀ J, 0 ≤ interMass P β w T J := interMass_nonneg P hβ0 hβ1
  have hzero : ∀ J : Finset (Fin N), k < J.card → interMass P β w T J = 0 := by
    intro J hJ
    have hv : ∀ s ≤ T, interaction P J (w s) =ᵐ[dataLaw P N] 0 := by
      intro s hs
      obtain ⟨f, hf2, hfdep, hfeq⟩ := hrep s hs
      have hws : w s = fun S => ∑ A ∈ univ.filter (fun A : Finset (Fin N) => A.card ≤ k),
          (1 : ℝ) • f A S := by funext S; rw [hfeq S]; simp
      rw [hws]
      filter_upwards [interaction_finsum_ae P _ (fun _ => (1 : ℝ))
        (fun A _ => (hf2 A).integrable (by norm_num)) J] with S hS
      rw [hS]
      refine sum_eq_zero fun A hA => ?_
      have hJA : ¬ J ⊆ A := fun h => by
        have := card_le_card h; have := (mem_filter.mp hA).2; omega
      rw [interaction_eq_zero_of_dependsOn P (hfdep A) hJA, smul_zero]
    have hall : ∀ᵐ S ∂(dataLaw P N), ∀ s ∈ range (T + 1), interaction P J (w s) S = 0 :=
      (Filter.eventually_all_finset _).2 fun s hs =>
        hv s (Nat.lt_succ_iff.mp (mem_range.mp hs))
    refine sum_eq_zero fun t ht => ?_
    have : ∫ S, ‖interaction P J (w t) S
        - ∑ s ∈ range (T + 1), weight β T s • interaction P J (w s) S‖ ^ 2 ∂(dataLaw P N) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hall] with S hS
      rw [hS t ht, sum_eq_zero fun s hs => by rw [hS s hs, smul_zero]]
      simp
    rw [this, mul_zero]
  have hΨ := jointPsi_eq P β hw
  have hVR := varReduction_eq_sum P (β := β) hw
  have hsingle : ∑ i, psiSingle P β w T i
      = ∑ J : Finset (Fin N), (J.card : ℝ) * interMass P β w T J := by
    simp_rw [psiSingle_eq_jointPsi, hΨ]
    exact sum_singleton_supsets _
  obtain ⟨_, hup⟩ := sum_card_bounds _ hD k hzero
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hsingle, inv_mul_le_iff₀ hkr, hVR]
  exact hup

end Main

end

end EMA
