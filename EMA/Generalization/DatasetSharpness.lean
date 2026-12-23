/-
Optimality clauses of `thm:dataset_memory` ("Both constants are optimal"; the order-`k` constant
`1/k` is optimal) for general deterministic schedules `β : ℕ → ℝ`.

The paper's example: independent symmetric signs `Z_i` and `w_t = a_t ∏_{i∈J} Z_i v` with `J ≠ ∅`,
`‖v‖ = 1`, `(a_t)` nonconstant with `a_0 = 0`. Here `𝒵 = Bool` with the uniform law (`signLaw`),
`sg true = 1`, `sg false = -1`, `v = 1 ∈ ℝ`, and `a_t = G·[t ≥ 1]`, so that `|w_{t+1} - w_t| ≤ G`
for any prescribed `G > 0`.

* `sign_example` : for every `N`, nonempty `J ⊆ {1..N}`, `0 < β_t < 1`, `T ≥ 1`, `G > 0`, the
  history is square integrable, depends only on the coordinates in `J`, has updates bounded by `G`,
  a strictly positive variance reduction, and `∑_i Ψ_{T,i} = |J| (∑_t q_{T,t} V_t - Ṽ_T)`.
* `dataset_memory_upper_sharp` (`J = {i}`), `dataset_memory_lower_sharp` (`J = univ`),
  `dataset_memory_order_sharp` (`|J| = k`).
-/
import EMA.Generalization.DatasetMemory

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- Uniform law on `Bool` (a symmetric sign). -/
def signLaw : Measure Bool := Measure.uniformOfFinset Finset.univ

lemma signLaw_real_singleton (b : Bool) : signLaw.real {b} = 1 / 2 := by
  simp [signLaw, Measure.real]

instance : IsProbabilityMeasure signLaw := by
  constructor
  rw [signLaw, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self (two_ne_zero) (ENNReal.ofNat_ne_top)]

/-- The sign `±1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

lemma integral_sg : ∫ b, sg b ∂signLaw = 0 := by
  rw [integral_fintype .of_finite]
  simp [signLaw_real_singleton, sg]

variable {N : ℕ}

/-- `χ_J(S) = ∏_{i ∈ J} sg(S_i)`. -/
def charJ (J : Finset (Fin N)) (S : Fin N → Bool) : ℝ := ∏ j ∈ J, sg (S j)

lemma charJ_sq (J : Finset (Fin N)) (S : Fin N → Bool) : charJ J S ^ 2 = 1 := by
  rw [charJ, ← prod_pow]; simp [sg_sq]

lemma abs_charJ (J : Finset (Fin N)) (S : Fin N → Bool) : |charJ J S| = 1 := by
  rw [charJ, abs_prod]; simp [abs_sg]

lemma integral_charJ {J : Finset (Fin N)} (hJ : J.Nonempty) :
    ∫ S, charJ J S ∂(dataLaw signLaw N) = 0 := by
  have h : (fun S : Fin N → Bool => charJ J S)
      = fun S => ∏ j : Fin N, (fun j (b : Bool) => if j ∈ J then sg b else 1) j (S j) := by
    funext S; simp only [charJ]; rw [prod_ite_mem univ J, univ_inter]
  have key := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin N => signLaw)
    (fun j (b : Bool) => if j ∈ J then sg b else 1)
  rw [h]
  refine key.trans ?_
  obtain ⟨i, hi⟩ := hJ
  refine prod_eq_zero (mem_univ i) ?_
  simp only [hi, if_true, integral_sg]

lemma measurable_of_bool {α : Type*} [MeasurableSpace α] (f : (Fin N → Bool) → α) :
    Measurable f := measurable_of_countable f

/-- The paper's step sequence: `a_0 = 0`, `a_t = G` for `t ≥ 1`. -/
def stepSeq (G : ℝ) (t : ℕ) : ℝ := if t = 0 then 0 else G

/-- The sign history `w_t(S) = a_t χ_J(S)`. -/
def signHist (G : ℝ) (J : Finset (Fin N)) (t : ℕ) (S : Fin N → Bool) : ℝ :=
  stepSeq G t * charJ J S

lemma memLp_signHist (G : ℝ) (J : Finset (Fin N)) (t : ℕ) :
    MemLp (signHist G J t) 2 (dataLaw signLaw N) := by
  refine MemLp.of_bound (measurable_of_bool _).aestronglyMeasurable |stepSeq G t|
    (Filter.Eventually.of_forall fun S => ?_)
  rw [signHist, Real.norm_eq_abs, abs_mul, abs_charJ, mul_one]

lemma centred_signHist (β : ℕ → ℝ) (G : ℝ) (J : Finset (Fin N)) (T t : ℕ) (S : Fin N → Bool) :
    centred β (signHist G J) T t S = (stepSeq G t - ema β (stepSeq G) T) * charJ J S := by
  simp only [centred, signHist, ema_eq_weighted, smul_eq_mul]
  rw [sub_mul, sum_mul]
  congr 1
  exact sum_congr rfl fun s _ => by ring

/-- Replacing coordinate `i` changes `χ_J` only if `i ∈ J`, and then
`∫∫ (χ_J(S) - χ_J(S_i))² = 2`. -/
lemma integral_charJ_replace_sq (J : Finset (Fin N)) (i : Fin N) :
    ∫ x, (charJ J x.1 - charJ J (Function.update x.1 i (x.2 i))) ^ 2
      ∂((dataLaw signLaw N).prod (dataLaw signLaw N)) = if i ∈ J then 2 else 0 := by
  by_cases hi : i ∈ J
  · rw [if_pos hi]
    have hpt : ∀ x : (Fin N → Bool) × (Fin N → Bool),
        (charJ J x.1 - charJ J (Function.update x.1 i (x.2 i))) ^ 2
          = 2 - 2 * (sg (x.1 i) * sg (x.2 i)) := by
      intro x
      have h1 : charJ J x.1 = sg (x.1 i) * ∏ j ∈ J.erase i, sg (x.1 j) :=
        (mul_prod_erase J _ hi).symm
      have h2 : charJ J (Function.update x.1 i (x.2 i))
          = sg (x.2 i) * ∏ j ∈ J.erase i, sg (x.1 j) := by
        rw [charJ, ← mul_prod_erase J _ hi, Function.update_self]
        congr 1
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      have h3 : (∏ j ∈ J.erase i, sg (x.1 j)) ^ 2 = 1 := by
        rw [← prod_pow]; simp [sg_sq]
      rw [h1, h2]
      set p := ∏ j ∈ J.erase i, sg (x.1 j)
      calc (sg (x.1 i) * p - sg (x.2 i) * p) ^ 2
          = p ^ 2 * (sg (x.1 i) ^ 2 + sg (x.2 i) ^ 2) - 2 * (sg (x.1 i) * sg (x.2 i)) * p ^ 2 := by
            ring
        _ = 2 - 2 * (sg (x.1 i) * sg (x.2 i)) := by rw [h3, sg_sq, sg_sq]; ring
    simp_rw [hpt]
    have hmul : ∫ x : (Fin N → Bool) × (Fin N → Bool), sg (x.1 i) * sg (x.2 i)
        ∂((dataLaw signLaw N).prod (dataLaw signLaw N)) = 0 := by
      rw [integral_prod_mul (f := fun S : Fin N → Bool => sg (S i))
        (g := fun S : Fin N → Bool => sg (S i))]
      have h : ∫ S : Fin N → Bool, sg (S i) ∂(dataLaw signLaw N) = 0 := by
        rw [integral_comp_mpE (measurePreserving_eval (fun _ : Fin N => signLaw) i)
          (g := sg) (measurable_of_countable sg).aestronglyMeasurable, integral_sg]
      rw [h, zero_mul]
    have hI : Integrable (fun x : (Fin N → Bool) × (Fin N → Bool) => 2 * (sg (x.1 i) * sg (x.2 i)))
        ((dataLaw signLaw N).prod (dataLaw signLaw N)) := Integrable.of_finite
    rw [integral_sub (integrable_const _) hI, integral_const, integral_const_mul, hmul]
    simp
  · rw [if_neg hi]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    have : charJ J (Function.update x.1 i (x.2 i)) = charJ J x.1 :=
      prod_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hji]
    simp [this]

lemma stepSeq_histMin_pos {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {G : ℝ} (hG : 0 < G) {T : ℕ} (hT : 1 ≤ T) :
    0 < ∑ t ∈ range (T + 1), weight β T t * (stepSeq G t - ema β (stepSeq G) T) ^ 2 := by
  set m := ema β (stepSeq G) T
  have hq : ∀ t, 0 ≤ weight β T t :=
    weight_nonneg (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) T
  have hq0 : 0 < weight β T 0 := by
    rw [weight_zero_right]
    exact retProd_pos hβ0 0 T
  have hqT : 0 < weight β T T := by
    simp [weight, show T ≠ 0 by omega]
    linarith [hβ1 (T - 1)]
  have hsub : ({0, T} : Finset ℕ) ⊆ range (T + 1) := by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun t => weight β T t * (stepSeq G t - m) ^ 2)
    hsub fun t _ _ => mul_nonneg (hq t) (sq_nonneg _)
  rw [sum_pair (show (0 : ℕ) ≠ T by omega)] at hle
  have h0 : stepSeq G 0 = 0 := by simp [stepSeq]
  have hT' : stepSeq G T = G := by simp [stepSeq, show T ≠ 0 by omega]
  rw [h0, hT'] at hle
  have : 0 < weight β T 0 * (0 - m) ^ 2 + weight β T T * (G - m) ^ 2 := by
    by_cases hm : m = 0
    · rw [hm]; simp only [sub_zero]; nlinarith [mul_pos hqT (pow_pos hG 2)]
    · have : 0 < (0 - m) ^ 2 := by positivity
      nlinarith [mul_pos hq0 this, mul_nonneg (hqT.le) (sq_nonneg (G - m))]
  linarith

/-- The sign example of `thm:dataset_memory`. -/
theorem sign_example {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {T : ℕ} (hT : 1 ≤ T)
    {G : ℝ} (hG : 0 < G) {J : Finset (Fin N)} (hJ : J.Nonempty) :
    (∀ t, MemLp (signHist G J t) 2 (dataLaw signLaw N)) ∧
    (∀ t S, |signHist G J (t + 1) S - signHist G J t S| ≤ G) ∧
    (∀ t (S S' : Fin N → Bool), (∀ j ∈ J, S j = S' j) → signHist G J t S = signHist G J t S') ∧
    0 < varReduction signLaw β (signHist G J) T ∧
    ∑ i, psiSingle signLaw β (signHist G J) T i
      = J.card * varReduction signLaw β (signHist G J) T := by
  set w := signHist G J (N := N)
  have hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw signLaw N) := fun t _ => memLp_signHist G J t
  set C := ∑ t ∈ range (T + 1), weight β T t * (stepSeq G t - ema β (stepSeq G) T) ^ 2 with hC
  have hVR : varReduction signLaw β w T = C := by
    rw [varReduction_eq signLaw hw]
    refine sum_congr rfl fun t _ => ?_
    congr 1
    have e1 : ∫ S, ‖centred β w T t S‖ ^ 2 ∂(dataLaw signLaw N)
        = (stepSeq G t - ema β (stepSeq G) T) ^ 2 := by
      simp_rw [w, centred_signHist, Real.norm_eq_abs, sq_abs, mul_pow, charJ_sq, mul_one]
      rw [integral_const]; simp
    have e2 : ∫ S, centred β w T t S ∂(dataLaw signLaw N) = 0 := by
      simp_rw [w, centred_signHist]
      rw [integral_const_mul, integral_charJ hJ, mul_zero]
    rw [e1, e2]; simp
  have hpsi : ∀ i, psiSingle signLaw β w T i = if i ∈ J then C else 0 := by
    intro i
    rw [psiSingle_eq_jointPsi, jointPsi_eq_integral signLaw β hw]
    have hd : ∀ t x, jointDiff {i} (centred β w T t) x
        = (stepSeq G t - ema β (stepSeq G) T)
          * (charJ J x.1 - charJ J (Function.update x.1 i (x.2 i))) := by
      intro t x
      simp only [jointDiff]
      rw [← insert_empty, sum_powerset_insert (notMem_empty i), powerset_empty, sum_singleton,
        sum_singleton, insert_empty, pw_empty, pw_singleton, centred_signHist, centred_signHist]
      simp; ring
    simp_rw [hd, Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul, integral_charJ_replace_sq]
    simp only [card_singleton, Nat.cast_one, sub_self, zpow_zero, one_mul]
    split_ifs
    · rw [hC, mul_sum]; exact sum_congr rfl fun t _ => by ring
    · simp
  refine ⟨fun t => memLp_signHist G J t, ?_, ?_, ?_, ?_⟩
  · intro t S
    rw [show signHist G J (t + 1) S - signHist G J t S
        = (stepSeq G (t + 1) - stepSeq G t) * charJ J S by simp only [signHist]; ring,
      abs_mul, abs_charJ, mul_one]
    have h1 : stepSeq G (t + 1) = G := by simp [stepSeq]
    rw [h1]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [stepSeq, abs_of_pos hG]
    · simp [stepSeq, ht.ne']; exact hG.le
  · intro t S S' h
    simp only [w, signHist, charJ]
    congr 1
    exact prod_congr rfl fun j hj => by rw [h j hj]
  · rw [hVR]; exact stepSeq_histMin_pos hβ0 hβ1 hG hT
  · simp_rw [hpsi]
    rw [sum_ite_mem univ J, univ_inter, sum_const, nsmul_eq_mul, hVR]

/-- The upper constant `1` in `eq:dataset_memory` is optimal: equality
`∑_t q V_t - Ṽ_T = ∑_i Ψ_{T,i} > 0` for a history depending on one coordinate. -/
theorem dataset_memory_upper_sharp {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) (i : Fin N) :
    (∀ t S, |signHist G {i} (t + 1) S - signHist G {i} t S| ≤ G) ∧
    0 < varReduction signLaw β (signHist G {i}) T ∧
    varReduction signLaw β (signHist G {i}) T = ∑ j, psiSingle signLaw β (signHist G {i}) T j := by
  obtain ⟨-, hb, -, hpos, hsum⟩ := sign_example hβ0 hβ1 hT hG (singleton_nonempty i)
  refine ⟨hb, hpos, ?_⟩
  rw [hsum]; simp

/-- The lower constant `1/N` in `eq:dataset_memory` is optimal: equality
`N⁻¹ ∑_i Ψ_{T,i} = ∑_t q V_t - Ṽ_T > 0` for a history depending on all `N ≥ 1` coordinates. -/
theorem dataset_memory_lower_sharp [NeZero N] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) :
    (∀ t S, |signHist G (univ : Finset (Fin N)) (t + 1) S
      - signHist G (univ : Finset (Fin N)) t S| ≤ G) ∧
    0 < varReduction signLaw β (signHist G (univ : Finset (Fin N))) T ∧
    (N : ℝ)⁻¹ * ∑ i, psiSingle signLaw β (signHist G (univ : Finset (Fin N))) T i
      = varReduction signLaw β (signHist G (univ : Finset (Fin N))) T := by
  obtain ⟨-, hb, -, hpos, hsum⟩ := sign_example hβ0 hβ1 hT hG (univ_nonempty (α := Fin N))
  refine ⟨hb, hpos, ?_⟩
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [hsum, card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- The order-`k` constant `1/k` of `dataset_memory_order` is optimal: for `1 ≤ k ≤ N` a history
of order exactly `k` (it depends only on `k` coordinates) attains
`k⁻¹ ∑_i Ψ_{T,i} = ∑_t q V_t - Ṽ_T > 0`, and it satisfies the order-`≤ k` hypothesis. -/
theorem dataset_memory_order_sharp {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∃ J : Finset (Fin N), J.card = k ∧
      (∀ t ≤ T, ∃ f : Finset (Fin N) → (Fin N → Bool) → ℝ,
        (∀ A, MemLp (f A) 2 (dataLaw signLaw N)) ∧
        (∀ A, ∀ s s' : Fin N → Bool, (∀ j ∈ A, s j = s' j) → f A s = f A s') ∧
        ∀ S, signHist G J t S = ∑ A ∈ univ.filter (fun A : Finset (Fin N) => A.card ≤ k), f A S) ∧
      (∀ t S, |signHist G J (t + 1) S - signHist G J t S| ≤ G) ∧
      0 < varReduction signLaw β (signHist G J) T ∧
      (k : ℝ)⁻¹ * ∑ i, psiSingle signLaw β (signHist G J) T i
        = varReduction signLaw β (signHist G J) T := by
  obtain ⟨J, -, hJk⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := k)
    (by simpa using hkN)
  have hJ : J.Nonempty := by
    rw [← card_pos, hJk]; omega
  obtain ⟨-, hb, hdep, hpos, hsum⟩ := sign_example hβ0 hβ1 hT hG hJ
  refine ⟨J, hJk, ?_, hb, hpos, ?_⟩
  · intro t _
    refine ⟨fun A S => if A = J then signHist G J t S else 0, fun A => ?_, fun A s s' h => ?_, ?_⟩
    · by_cases hA : A = J
      · simp only [hA, if_true]; exact memLp_signHist G J t
      · simp only [hA, if_false]; exact memLp_const 0
    · by_cases hA : A = J
      · subst hA; simp only [if_true]; exact hdep t s s' h
      · simp [hA]
    · intro S
      rw [sum_ite_eq' _ J]
      rw [if_pos (by simp [hJk])]
  · have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [hsum, hJk, ← mul_assoc, inv_mul_cancel₀ hkr, one_mul]

end

end EMA
