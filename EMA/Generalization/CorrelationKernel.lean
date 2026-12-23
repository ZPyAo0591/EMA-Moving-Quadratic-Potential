/-
Deterministic correlation kernel and `ρ_T(r)` properties for general schedules `β : ℕ → ℝ`,
used by `thm:correlation_stability`, `lem:response_mass`, and `thm:correlated_predictive_benefit`.

* `rhoT_nonneg`, `rhoT_le_one`, `rhoT_tendsto_zero` : `ρ_T(r) → 0` whenever `β_{0:T} → 0` and
  `r ∈ [0, 1)`.
* `chiStar_nonneg`, `chiStar_le_one`, `chiStar_sub_chiT_le`, `chiStar_tendsto_of_chiT_tendsto` :
  `χ*_T(r) - χ_T(r) → 0` whenever `β_{0:T} → 0`.
-/
import EMA.Generalization.TemporalKernel

namespace EMA

open Finset Filter Topology

noncomputable section

lemma rhoT_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (T : ℕ) : 0 ≤ rhoT β r T :=
  sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 T t) (pow_nonneg hr0 t)

lemma rhoT_le_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) : rhoT β r T ≤ 1 := by
  calc rhoT β r T
      ≤ ∑ t ∈ range (T + 1), weight β T t := by
        refine sum_le_sum fun t _ => ?_
        exact mul_le_of_le_one_right (weight_nonneg hβ0 hβ1 T t) (pow_le_one₀ hr0 hr1)
    _ = 1 := weight_sum β T

lemma rhoT_sub_weight_zero_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (T : ℕ) : 0 ≤ rhoT β r T - weight β T 0 := by
  have h : rhoT β r T - weight β T 0 = ∑ t ∈ range T, weight β T (t + 1) * r ^ (t + 1) := by
    unfold rhoT; rw [sum_range_succ', pow_zero, mul_one]; ring
  rw [h]
  exact sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 T _) (pow_nonneg hr0 _)

lemma rhoT_sub_weight_zero_le_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) : rhoT β r T - weight β T 0 ≤ 1 := by
  linarith [rhoT_le_one hβ0 hβ1 hr0 hr1 T, weight_nonneg hβ0 hβ1 T 0]

/-- When `β_t ∈ (0, 1]` and `β_{0:T} → 0`, `ρ_T(r) → 0` for every `r ∈ [0, 1)`. -/
theorem rhoT_tendsto_zero {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0)) :
    Tendsto (rhoT β r) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrpow : Tendsto (fun K : ℕ => r ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hrpow) (ε / 2) (by linarith)
  have hrK : r ^ K < ε / 2 := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 K)] at this
    exact this
  set C : ℝ := ∑ t ∈ range K, (retProd β 0 t)⁻¹ with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun t _ => inv_nonneg.mpr (retProd_pos hβ0 0 t).le
  have hprod_tend : Tendsto (fun T => retProd β 0 T * C) atTop (𝓝 0) := by
    simpa using hvan.mul_const C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hprod_tend) (ε / 2) (by linarith)
  refine ⟨max K N, fun T hT => ?_⟩
  have hKT : K ≤ T := le_trans (le_max_left K N) hT
  have hNT : N ≤ T := le_trans (le_max_right K N) hT
  have hhead_small : retProd β 0 T * C < ε / 2 := by
    have := hN T hNT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (retProd_pos hβ0 0 T).le hC0)] at this
    exact this
  have hsplit : rhoT β r T
      = ∑ t ∈ range K, weight β T t * r ^ t + ∑ t ∈ Ico K (T + 1), weight β T t * r ^ t := by
    unfold rhoT
    rw [← sum_range_add_sum_Ico _ (by omega : K ≤ T + 1)]
  have hhead : ∑ t ∈ range K, weight β T t * r ^ t ≤ retProd β 0 T * C := by
    calc ∑ t ∈ range K, weight β T t * r ^ t
        ≤ ∑ t ∈ range K, weight β T t := by
          refine sum_le_sum fun t _ => ?_
          exact mul_le_of_le_one_right
            (weight_nonneg (fun k => (hβ0 k).le) hβ1 T t) (pow_le_one₀ hr0 hr1.le)
      _ ≤ ∑ t ∈ range K, retProd β 0 T * (retProd β 0 t)⁻¹ := by
          refine sum_le_sum fun t ht => ?_
          have htK : t < K := mem_range.mp ht
          have htT : t ≤ T := by omega
          have hwt_le : weight β T t ≤ retProd β t T := by
            by_cases ht0 : t = 0
            · subst ht0; rw [weight_zero_right]
            · rw [weight_of_pos ht0]
              have h1m : 1 - β (t - 1) ≤ 1 := by linarith [hβ0 (t - 1)]
              exact mul_le_of_le_one_left (retProd_pos hβ0 t T).le h1m
          have hfac : retProd β 0 T = retProd β 0 t * retProd β t T :=
            (retProd_mul β (Nat.zero_le t) htT).symm
          have hpos : 0 < retProd β 0 t := retProd_pos hβ0 0 t
          have heq : retProd β t T = retProd β 0 T * (retProd β 0 t)⁻¹ := by
            rw [hfac, mul_comm (retProd β 0 t), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
          linarith
      _ = retProd β 0 T * C := by rw [← mul_sum]
  have htail : ∑ t ∈ Ico K (T + 1), weight β T t * r ^ t ≤ r ^ K := by
    calc ∑ t ∈ Ico K (T + 1), weight β T t * r ^ t
        ≤ ∑ t ∈ Ico K (T + 1), weight β T t * r ^ K := by
          refine sum_le_sum fun t ht => ?_
          refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg (fun k => (hβ0 k).le) hβ1 T t)
          exact pow_le_pow_of_le_one hr0 hr1.le (mem_Ico.mp ht).1
      _ = (∑ t ∈ Ico K (T + 1), weight β T t) * r ^ K := by rw [← sum_mul]
      _ ≤ 1 * r ^ K := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 K)
          rw [← weight_sum β T]
          exact sum_le_sum_of_subset_of_nonneg
            (fun t ht => mem_range.mpr (mem_Ico.mp ht).2)
            (fun t _ _ => weight_nonneg (fun k => (hβ0 k).le) hβ1 T t)
      _ = r ^ K := one_mul _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rhoT_nonneg (fun k => (hβ0 k).le) hβ1 hr0 T)]
  linarith

lemma chiStar_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (T : ℕ) : 0 ≤ chiStar β r T :=
  sum_nonneg fun s _ => sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (weight_nonneg hβ0 hβ1 T s) (weight_nonneg hβ0 hβ1 T t))
      (pow_nonneg hr0 _)

lemma chiStar_le_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) : chiStar β r T ≤ 1 := by
  calc chiStar β r T
      ≤ ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1), weight β T s * weight β T t := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        exact mul_le_of_le_one_right
          (mul_nonneg (weight_nonneg hβ0 hβ1 T s) (weight_nonneg hβ0 hβ1 T t))
          (pow_le_one₀ hr0 hr1)
    _ = (∑ t ∈ range (T + 1), weight β T t) ^ 2 := by rw [sq, sum_mul_sum]
    _ = 1 := by rw [weight_sum, one_pow]

lemma chiStar_sub_chiT_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (T : ℕ) : 0 ≤ chiStar β r T - chiT β r T := by
  rw [chiStar_split]
  have h1 : 0 ≤ weight β T 0 := weight_nonneg hβ0 hβ1 T 0
  have h2 : 0 ≤ rhoT β r T - weight β T 0 := rhoT_sub_weight_zero_nonneg hβ0 hβ1 hr0 T
  nlinarith

lemma chiStar_sub_chiT_le {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) :
    chiStar β r T - chiT β r T ≤ 3 * retProd β 0 T := by
  rw [chiStar_split]
  have hq0 : weight β T 0 = retProd β 0 T := weight_zero_right β T
  have h0 : 0 ≤ retProd β 0 T := retProd_nonneg hβ0 0 T
  have h1 : retProd β 0 T ≤ 1 := retProd_le_one hβ0 hβ1 0 T
  have hr : rhoT β r T - weight β T 0 ≤ 1 := rhoT_sub_weight_zero_le_one hβ0 hβ1 hr0 hr1 T
  rw [hq0]
  nlinarith

/-- Whenever `β_{0:T} → 0`, `χ*_T(r) - χ_T(r) → 0` for every `r ∈ [0, 1]`. -/
theorem chiStar_sub_chiT_tendsto_zero {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0)) :
    Tendsto (fun T => chiStar β r T - chiT β r T) atTop (𝓝 0) :=
  squeeze_zero (chiStar_sub_chiT_nonneg hβ0 hβ1 hr0)
    (chiStar_sub_chiT_le hβ0 hβ1 hr0 hr1) (by simpa using hvan.const_mul 3)

/-- Whenever `β_{0:T} → 0` and `χ_T(r) → L`, `χ*_T(r) → L` as well. -/
theorem chiStar_tendsto_of_chiT_tendsto {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r L : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0))
    (hchi : Tendsto (chiT β r) atTop (𝓝 L)) :
    Tendsto (chiStar β r) atTop (𝓝 L) := by
  have h := (chiStar_sub_chiT_tendsto_zero hβ0 hβ1 hr0 hr1 hvan).add hchi
  rw [zero_add] at h
  exact h.congr fun T => by ring

end

end EMA
