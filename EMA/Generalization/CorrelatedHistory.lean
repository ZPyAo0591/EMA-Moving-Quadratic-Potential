/-
Expected historical potential of a correlated history (proof of
`thm:correlated_predictive_benefit`, `eq:correlated_history_potential`).

* `two_histMin_endpoint` : `2 c_T = ∑_t q_{T,t} ‖w_t‖² - ‖w̃_T‖²` (any real `β`, any sequence).
* `two_histMin_add` : pathwise expansion of `2 c_T(w̄ + a)`.
* `expected_two_histMin_correlated` : for a deterministic mean `w̄` and centred square-integrable
  `a_t` with `E⟨a_i, a_j⟩ = V r^{|i-j|}`, `2 E c_T = 2 c_T(w̄) + V (1 - χ*_T(β, r))`.
* `online_telescope` : every sequence is the online trajectory with `α_t = 1`,
  `u_t = w_t - w_{t+1}`.
* `norm_sub_le_of_steps` : `‖w̄_t - w̄_T‖ ≤ υ (T - t)` from `‖w̄_{s+1} - w̄_s‖ ≤ υ`.
* `integral_comp_eq_of_map_eq` : equal marginal laws give equal expectations.
-/
import EMA.Generalization.HistoricalLearning
import EMA.Auxiliary.ConditionalMoments
import EMA.Tracking.WorstCase

namespace EMA

open Finset MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

section Pathwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Endpoint identity `2 c_T = ∑_t q_{T,t} ‖w_t‖² - ‖w̃_T‖²` (for every real `β`). -/
theorem two_histMin_endpoint (β : ℝ) (w : ℕ → E) (T : ℕ) :
    2 * histMin β w T
      = ∑ t ∈ range (T + 1), weight β T t * ‖w t‖ ^ 2 - ‖ema β w T‖ ^ 2 := by
  have h := weighted_quadPot_shift (range (T + 1)) (weight β T) w (weight_sum β T)
    isSymmetric_id (0 : E)
  rw [← ema_eq_weighted] at h
  simp only [quadPot_id, zero_sub, norm_neg] at h
  rw [histMin_eq]
  have e1 : ∑ t ∈ range (T + 1), weight β T t * (1 / 2 * ‖w t‖ ^ 2)
      = (1 / 2) * ∑ t ∈ range (T + 1), weight β T t * ‖w t‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ range (T + 1), weight β T t * (1 / 2 * ‖ema β w T - w t‖ ^ 2)
      = (1 / 2) * ∑ t ∈ range (T + 1), weight β T t * ‖w t - ema β w T‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by rw [norm_sub_rev]; ring
  rw [e1, e2] at h
  linarith

lemma ema_add (β : ℝ) (w a : ℕ → E) (T : ℕ) :
    ema β (fun t => w t + a t) T = ema β w T + ema β a T := by
  simp only [ema_eq_weighted, smul_add, sum_add_distrib]

/-- Pathwise expansion of `2 c_T(w̄ + a)`. -/
theorem two_histMin_add (β : ℝ) (w a : ℕ → E) (T : ℕ) :
    2 * histMin β (fun t => w t + a t) T
      = 2 * histMin β w T
        + 2 * (∑ t ∈ range (T + 1), weight β T t * ⟪w t, a t⟫ - ⟪ema β w T, ema β a T⟫)
        + (∑ t ∈ range (T + 1), weight β T t * ‖a t‖ ^ 2 - ‖ema β a T‖ ^ 2) := by
  rw [two_histMin_endpoint, two_histMin_endpoint, ema_add, norm_add_sq_real]
  simp only [norm_add_sq_real, mul_add, sum_add_distrib]
  rw [mul_sub, mul_sum]
  have : ∑ t ∈ range (T + 1), weight β T t * (2 * ⟪w t, a t⟫)
      = ∑ t ∈ range (T + 1), 2 * (weight β T t * ⟪w t, a t⟫) :=
    sum_congr rfl fun t _ => by ring
  rw [this]
  ring

/-- Every sequence is an online trajectory with unit steps and `u_t = w_t - w_{t+1}`. -/
lemma online_telescope (w : ℕ → E) :
    online (w 0) (fun _ => 1) (fun t => w t - w (t + 1)) = w := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [online_succ, ih, one_smul]; abel

/-- `‖w_t - w_T‖ ≤ υ (T - t)` for `t ≤ T` under `‖w_{s+1} - w_s‖ ≤ υ`. -/
lemma norm_sub_le_of_steps (w : ℕ → E) {υ : ℝ} (hυ : ∀ s, ‖w (s + 1) - w s‖ ≤ υ) {t T : ℕ}
    (ht : t ≤ T) : ‖w t - w T‖ ≤ υ * ((T : ℝ) - t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hυ (t + k)
    calc ‖w t - w (t + (k + 1))‖ ≤ ‖w t - w (t + k)‖ + ‖w (t + k) - w (t + k + 1)‖ := by
          rw [← add_assoc]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ υ * (((t + k : ℕ) : ℝ) - t) + υ := by
          rw [norm_sub_rev (w (t + k))]; exact add_le_add h1 h2
      _ = υ * (((t + (k + 1) : ℕ) : ℝ) - t) := by push_cast; ring

end Pathwise

section Expectation

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma memLp_ema [IsFiniteMeasure μ] (β : ℝ) {a : ℕ → Ω → E} {T : ℕ}
    (ha : ∀ t ≤ T, MemLp (a t) 2 μ) : MemLp (fun ω => ema β (fun t => a t ω) T) 2 μ := by
  simp_rw [ema_eq_weighted]
  exact memLp_finsetSum _ fun t ht => (ha t (Nat.lt_succ_iff.mp (mem_range.mp ht))).const_smul _

/-- `eq:correlated_history_potential`: `2 E c_T = 2 c_T(w̄) + V (1 - χ*_T(β, r))` for a
deterministic mean `w̄`, centred square-integrable `a_t` (`t ≤ T`) with
`E⟨a_i, a_j⟩ = V r^{|i-j|}` for `i, j ≤ T`. Valid for every real `β`. -/
theorem expected_two_histMin_correlated [IsProbabilityMeasure μ] (β : ℝ) (wbar : ℕ → E)
    {a : ℕ → Ω → E} {T : ℕ} (ha : ∀ t ≤ T, MemLp (a t) 2 μ)
    (hcent : ∀ t ≤ T, ∫ ω, a t ω ∂μ = 0) {V r : ℝ}
    (hcov : ∀ i ≤ T, ∀ j ≤ T, ∫ ω, ⟪a i ω, a j ω⟫ ∂μ = V * r ^ (Int.natAbs ((i : ℤ) - j))) :
    Integrable (fun ω => histMin β (fun t => wbar t + a t ω) T) μ ∧
    2 * ∫ ω, histMin β (fun t => wbar t + a t ω) T ∂μ
      = 2 * histMin β wbar T + V * (1 - chiStar β r T) := by
  have hmem : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hai : ∀ t ≤ T, Integrable (a t) μ := fun t ht => (ha t ht).integrable (by norm_num)
  have hE := memLp_ema β ha
  have hEi : Integrable (fun ω => ema β (fun t => a t ω) T) μ := hE.integrable (by norm_num)
  have hEint : ∫ ω, ema β (fun t => a t ω) T ∂μ = 0 := by
    simp_rw [ema_eq_weighted]
    have hsi : ∀ t ∈ range (T + 1), Integrable (fun ω => weight β T t • a t ω) μ :=
      fun t ht => (hai t (hmem t ht)).smul _
    rw [integral_finsetSum _ hsi]
    refine sum_eq_zero fun t ht => ?_
    rw [integral_smul, hcent t (hmem t ht), smul_zero]
  -- the first random term
  have hX1a : ∀ t ∈ range (T + 1), Integrable (fun ω => weight β T t * ⟪wbar t, a t ω⟫) μ :=
    fun t ht => ((hai t (hmem t ht)).const_inner _).const_mul _
  have hX1b : Integrable (fun ω => ⟪ema β wbar T, ema β (fun t => a t ω) T⟫) μ :=
    hEi.const_inner _
  have hX1i : Integrable (fun ω => ∑ t ∈ range (T + 1), weight β T t * ⟪wbar t, a t ω⟫
      - ⟪ema β wbar T, ema β (fun t => a t ω) T⟫) μ :=
    (integrable_finsetSum _ hX1a).sub hX1b
  have hX1int : ∫ ω, (∑ t ∈ range (T + 1), weight β T t * ⟪wbar t, a t ω⟫
      - ⟪ema β wbar T, ema β (fun t => a t ω) T⟫) ∂μ = 0 := by
    rw [integral_sub (integrable_finsetSum _ hX1a) hX1b, integral_finsetSum _ hX1a,
      integral_inner hEi, hEint, inner_zero_right, sub_zero]
    refine sum_eq_zero fun t ht => ?_
    rw [integral_const_mul, integral_inner (hai t (hmem t ht)), hcent t (hmem t ht),
      inner_zero_right, mul_zero]
  have hnorm : ∀ t ≤ T, ∫ ω, ‖a t ω‖ ^ 2 ∂μ = V := by
    intro t ht
    have := hcov t ht t ht
    simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one, real_inner_self_eq_norm_sq] at this
    exact this
  have hsq : ∀ ω, ‖ema β (fun t => a t ω) T‖ ^ 2 = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * ⟪a i ω, a j ω⟫ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, ema_eq_weighted, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hinner_i : ∀ i ∈ range (T + 1), Integrable (fun ω => ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * ⟪a i ω, a j ω⟫) μ := fun i hi =>
    integrable_finsetSum _ fun j hj =>
      (integrable_inner_of_memLp (ha i (hmem i hi)) (ha j (hmem j hj))).const_mul _
  have hsqi : Integrable (fun ω => ‖ema β (fun t => a t ω) T‖ ^ 2) μ := by
    simp_rw [hsq]; exact integrable_finsetSum _ hinner_i
  have hsqint : ∫ ω, ‖ema β (fun t => a t ω) T‖ ^ 2 ∂μ = V * chiStar β r T := by
    simp_rw [hsq]
    rw [integral_finsetSum _ hinner_i, chiStar, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j hj =>
      (integrable_inner_of_memLp (ha i (hmem i hi)) (ha j (hmem j hj))).const_mul _, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, hcov i (hmem i hi) j (hmem j hj)]
    ring
  have hnormi : ∀ t ∈ range (T + 1), Integrable (fun ω => weight β T t * ‖a t ω‖ ^ 2) μ :=
    fun t ht => (integrable_norm_sq_of_memLp (ha t (hmem t ht))).const_mul _
  have hX2i : Integrable (fun ω => ∑ t ∈ range (T + 1), weight β T t * ‖a t ω‖ ^ 2
      - ‖ema β (fun t => a t ω) T‖ ^ 2) μ := (integrable_finsetSum _ hnormi).sub hsqi
  have hX2int : ∫ ω, (∑ t ∈ range (T + 1), weight β T t * ‖a t ω‖ ^ 2
      - ‖ema β (fun t => a t ω) T‖ ^ 2) ∂μ = V * (1 - chiStar β r T) := by
    rw [integral_sub (integrable_finsetSum _ hnormi) hsqi, integral_finsetSum _ hnormi, hsqint]
    have : ∑ t ∈ range (T + 1), ∫ ω, weight β T t * ‖a t ω‖ ^ 2 ∂μ = V := by
      rw [show V = ∑ t ∈ range (T + 1), weight β T t * V by rw [← sum_mul, weight_sum, one_mul]]
      refine sum_congr rfl fun t ht => ?_
      rw [integral_const_mul, hnorm t (hmem t ht)]
    rw [this]; ring
  have hpath : (fun ω => histMin β (fun t => wbar t + a t ω) T)
      = fun ω => histMin β wbar T
        + (∑ t ∈ range (T + 1), weight β T t * ⟪wbar t, a t ω⟫
          - ⟪ema β wbar T, ema β (fun t => a t ω) T⟫)
        + (1 / 2) * (∑ t ∈ range (T + 1), weight β T t * ‖a t ω‖ ^ 2
          - ‖ema β (fun t => a t ω) T‖ ^ 2) := by
    funext ω
    have := two_histMin_add β wbar (fun t => a t ω) T
    linarith
  have hint : Integrable (fun ω => histMin β (fun t => wbar t + a t ω) T) μ := by
    rw [hpath]
    exact ((integrable_const _).add hX1i).add (hX2i.const_mul _)
  refine ⟨hint, ?_⟩
  have hA : Integrable (fun ω => histMin β wbar T
      + (∑ t ∈ range (T + 1), weight β T t * ⟪wbar t, a t ω⟫
        - ⟪ema β wbar T, ema β (fun t => a t ω) T⟫)) μ := (integrable_const _).add hX1i
  have hB : Integrable (fun ω => (1 / 2 : ℝ) * (∑ t ∈ range (T + 1), weight β T t * ‖a t ω‖ ^ 2
      - ‖ema β (fun t => a t ω) T‖ ^ 2)) μ := hX2i.const_mul _
  rw [hpath, integral_add hA hB, integral_add (integrable_const _) hX1i, integral_const_mul,
    hX1int, hX2int, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Equal marginal laws give equal expectations and the same integrability. -/
lemma integral_comp_eq_of_map_eq [MeasurableSpace E] {a b : Ω → E} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) (hab : μ.map a = μ.map b) {φ : E → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.map a)) :
    ∫ ω, φ (a ω) ∂μ = ∫ ω, φ (b ω) ∂μ ∧
      (Integrable (fun ω => φ (a ω)) μ ↔ Integrable (fun ω => φ (b ω)) μ) := by
  have hφb : AEStronglyMeasurable φ (μ.map b) := hab ▸ hφ
  refine ⟨?_, ?_⟩
  · rw [← integral_map ha hφ, ← integral_map hb hφb, hab]
  · rw [← Function.comp_def, ← Function.comp_def, ← integrable_map_measure hφ ha,
      ← integrable_map_measure hφb hb, hab]

end Expectation

end

end EMA
