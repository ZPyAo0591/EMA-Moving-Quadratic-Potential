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

/-- A convergent affine recursion with a strictly contractive limiting coefficient. -/
private theorem affine_tendsto {x a d : ℕ → ℝ} {A D L : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hd : Tendsto d atTop (𝓝 D))
    (hA : |A| < 1) (hfix : L = A * L + D)
    (hstep : ∀ n, x (n + 1) = a n * x n + d n) :
    Tendsto x atTop (𝓝 L) := by
  let b : ℝ := (|A| + 1) / 2
  have hb0 : 0 ≤ b := by dsimp [b]; linarith [abs_nonneg A]
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hbA : |A| < b := by dsimp [b]; linarith
  let f : ℕ → ℝ := fun n => a n * L + d n - L
  have hf : Tendsto f atTop (𝓝 0) := by
    have h := ((ha.mul_const L).add hd).sub_const L
    have heq : A * L + D - L = 0 := by linarith
    rw [heq] at h
    exact h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ha) (b - |A|) (sub_pos.mpr hbA)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hf) ((1 - b) * (ε / 2))
    (mul_pos (sub_pos.mpr hb1) (by linarith))
  let N := max N₁ N₂
  have hab : ∀ n ≥ N, |a n| ≤ b := by
    intro n hn
    have h := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq] at h
    have ht := abs_add_le (a n - A) A
    rw [sub_add_cancel] at ht
    linarith
  have hfb : ∀ n ≥ N, |f n| ≤ (1 - b) * (ε / 2) := by
    intro n hn
    have h := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hbound : ∀ k : ℕ, |x (N + k) - L| ≤ b ^ k * |x N - L| + ε / 2 := by
    intro k
    induction k with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith
    | succ k ih =>
      have hn : N ≤ N + k := by omega
      have he : x (N + (k + 1)) - L = a (N + k) * (x (N + k) - L) + f (N + k) := by
        rw [show N + (k + 1) = (N + k) + 1 by omega, hstep]
        dsimp [f]; ring
      calc |x (N + (k + 1)) - L|
          ≤ |a (N + k)| * |x (N + k) - L| + |f (N + k)| := by
            rw [he, ← abs_mul]; exact abs_add_le _ _
        _ ≤ b * |x (N + k) - L| + (1 - b) * (ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (hab _ hn) (abs_nonneg _)) (hfb _ hn)
        _ ≤ b * (b ^ k * |x N - L| + ε / 2) + (1 - b) * (ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hb0) le_rfl
        _ = b ^ (k + 1) * |x N - L| + ε / 2 := by rw [pow_succ]; ring
  have hp : Tendsto (fun k : ℕ => b ^ k * |x N - L|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const |x N - L|
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hp) (ε / 2) (by linarith)
  refine ⟨N + K, fun n hn => ?_⟩
  have hNk : N + (n - N) = n := by omega
  have hh := hbound (n - N)
  rw [hNk] at hh
  have hk := hK (n - N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hb0 _) (abs_nonneg _))] at hk
  rw [Real.dist_eq]
  linarith

/-- Reverse-age moment (not `rhoT`, which uses forward time). -/
def ageMoment (β : ℕ → ℝ) (r : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 T, weight β T t * r ^ (T - t)

theorem ageMoment_succ (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    ageMoment β r (T + 1) = β T * r * ageMoment β r T + (1 - β T) := by
  unfold ageMoment
  rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1), weight_succ_self]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have htT := (mem_Icc.mp ht).2
  rw [weight_succ_of_le β htT, show T + 1 - t = (T - t) + 1 by omega, pow_succ]
  ring

/-- Finite recurrence for the time-zero-excluded correlation kernel. -/
theorem chiT_succ (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    chiT β r (T + 1) = β T ^ 2 * chiT β r T + (1 - β T) ^ 2
      + 2 * β T * (1 - β T) * r * ageMoment β r T := by
  unfold chiT
  rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1)]
  simp_rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1)]
  rw [sum_add_distrib]
  have hcore : (∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
      weight β (T + 1) s * weight β (T + 1) t * r ^ (Int.natAbs ((s : ℤ) - t)))
      = β T ^ 2 * ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
        weight β T s * weight β T t * r ^ (Int.natAbs ((s : ℤ) - t)) := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [weight_succ_of_le β (mem_Icc.mp hs).2, weight_succ_of_le β (mem_Icc.mp ht).2]
    ring
  have hrow : (∑ s ∈ Icc 1 T, weight β (T + 1) s * weight β (T + 1) (T + 1)
      * r ^ (Int.natAbs ((s : ℤ) - (T + 1 : ℕ))))
      = β T * (1 - β T) * r * ageMoment β r T := by
    unfold ageMoment
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hsT := (mem_Icc.mp hs).2
    rw [weight_succ_of_le β hsT, weight_succ_self,
      show Int.natAbs ((s : ℤ) - (T + 1 : ℕ)) = (T - s) + 1 by omega, pow_succ]
    ring
  have hcol : (∑ t ∈ Icc 1 T, weight β (T + 1) (T + 1) * weight β (T + 1) t
      * r ^ (Int.natAbs (((T + 1 : ℕ) : ℤ) - t)))
      = β T * (1 - β T) * r * ageMoment β r T := by
    unfold ageMoment
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have htT := (mem_Icc.mp ht).2
    rw [weight_succ_of_le β htT, weight_succ_self,
      show Int.natAbs (((T + 1 : ℕ) : ℤ) - t) = (T - t) + 1 by omega, pow_succ]
    ring
  have hdiag : weight β (T + 1) (T + 1) * weight β (T + 1) (T + 1)
      * r ^ (Int.natAbs (((T + 1 : ℕ) : ℤ) - (T + 1 : ℕ))) = (1 - β T) ^ 2 := by
    simp [pow_two]
  rw [hcore, hrow, hcol, hdiag]
  ring

/-- Vanishing initial weight under a convergent schedule. -/
theorem retProd_tendsto_zero_of_beta_tendsto {β : ℕ → ℝ} {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hb : Tendsto β atTop (𝓝 b)) :
    Tendsto (fun T => retProd β 0 T) atTop (𝓝 0) := by
  refine affine_tendsto (x := fun T => retProd β 0 T) (a := β) (d := fun _ => 0)
    hb tendsto_const_nhds (by rwa [abs_of_pos hb0]) (by ring) ?_
  intro n
  rw [retProd_succ_right β (Nat.zero_le n)]
  ring

/-- E.22: convergence of the time-zero-excluded kernel. -/
theorem chiT_tendsto_chiLim {β : ℕ → ℝ} {b r : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : Tendsto β atTop (𝓝 b)) : Tendsto (chiT β r) atTop (𝓝 (chiLim b r)) := by
  have hbr0 : 0 ≤ b * r := mul_nonneg hb0.le hr0
  have hbr1 : b * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hb0.le hr1) hb1
  have hden : 1 - b * r ≠ 0 := (sub_pos.mpr hbr1).ne'
  have hplus : 1 + b ≠ 0 := by linarith
  let m := (1 - b) / (1 - b * r)
  have hm : Tendsto (ageMoment β r) atTop (𝓝 m) := by
    refine affine_tendsto (a := fun n => β n * r) (d := fun n => 1 - β n)
      (hb.mul_const r) (tendsto_const_nhds.sub hb) (by rwa [abs_of_nonneg hbr0]) ?_
      (ageMoment_succ β r)
    dsimp [m]
    field_simp [hden]
    <;> ring
  have hd : Tendsto (fun n => (1 - β n) ^ 2 + 2 * β n * (1 - β n) * r * ageMoment β r n)
      atTop (𝓝 ((1 - b) ^ 2 + 2 * b * (1 - b) * r * m)) := by
    have hsub : Tendsto (fun n => 1 - β n) atTop (𝓝 (1 - b)) := tendsto_const_nhds.sub hb
    exact (hsub.pow 2).add ((((hb.const_mul 2).mul hsub).mul_const r).mul hm)
  refine affine_tendsto (a := fun n => β n ^ 2) (d := fun n =>
    (1 - β n) ^ 2 + 2 * β n * (1 - β n) * r * ageMoment β r n)
    (hb.pow 2) hd (by rw [abs_of_nonneg (sq_nonneg b)]; nlinarith [mul_pos hb0 (sub_pos.mpr hb1)]) ?_ ?_
  · unfold chiLim
    dsimp [m]
    field_simp [hden, hplus]
    <;> ring
  · intro n
    rw [chiT_succ] <;> ring

/-- E.22: convergence of both correlation kernels. -/
theorem chi_kernels_tendsto_chiLim {β : ℕ → ℝ} {b r : ℝ}
    (hβ0 : ∀ n, 0 < β n) (hβ1 : ∀ n, β n < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : Tendsto β atTop (𝓝 b)) :
    Tendsto (chiT β r) atTop (𝓝 (chiLim b r)) ∧
    Tendsto (chiStar β r) atTop (𝓝 (chiLim b r)) := by
  have hchi := chiT_tendsto_chiLim hb0 hb1 hr0 hr1 hb
  exact ⟨hchi, chiStar_tendsto_of_chiT_tendsto (fun n => (hβ0 n).le)
    (fun n => (hβ1 n).le) hr0 hr1 (retProd_tendsto_zero_of_beta_tendsto hb0 hb1 hb) hchi⟩

/-- A bounded real sequence and a positive affine transform with a vanishing
error have the corresponding affine limsup. Bounds are explicit because real
limsup is only meaningful for eventually bounded sequences. -/
theorem limsup_affine_vanishing_error (f g : ℕ → ℝ) {a b : ℝ} (ha : 0 < a)
    (hf : ∃ l u : ℝ, ∀ n, l ≤ f n ∧ f n ≤ u)
    (hg : ∃ l u : ℝ, ∀ n, l ≤ g n ∧ g n ≤ u)
    (he : Tendsto (fun n => g n - (a * f n + b)) atTop (𝓝 0)) :
    limsup g atTop = a * limsup f atTop + b := by
  obtain ⟨fl, fu, hf⟩ := hf
  obtain ⟨gl, gu, hg⟩ := hg
  have hfl : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f := ⟨fl, by
    change ∀ᶠ n in (atTop : Filter ℕ), fl ≤ f n
    exact Eventually.of_forall fun n => (hf n).1⟩
  have hfu : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) f := ⟨fu, by
    change ∀ᶠ n in (atTop : Filter ℕ), f n ≤ fu
    exact Eventually.of_forall fun n => (hf n).2⟩
  have hgl : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) g := ⟨gl, by
    change ∀ᶠ n in (atTop : Filter ℕ), gl ≤ g n
    exact Eventually.of_forall fun n => (hg n).1⟩
  have hgu : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) g := ⟨gu, by
    change ∀ᶠ n in (atTop : Filter ℕ), g n ≤ gu
    exact Eventually.of_forall fun n => (hg n).2⟩
  obtain ⟨s, hs, hst⟩ := exists_seq_tendsto_limsup (u := f) hfl.isCobounded_le hfu
  obtain ⟨t, ht, htt⟩ := exists_seq_tendsto_limsup (u := g) hgl.isCobounded_le hgu
  have hgs : Tendsto (g ∘ s) atTop (𝓝 (a * limsup f atTop + b)) := by
    have h := ((hs.const_mul a).add_const b).add (he.comp hst)
    simp only [add_zero] at h
    exact h.congr fun n => by simp only [Function.comp_apply]; ring
  have hft : Tendsto (f ∘ t) atTop (𝓝 ((limsup g atTop - b) / a)) := by
    have h := ((ht.sub (he.comp htt)).sub_const b).div_const a
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    field_simp [ha.ne'] <;> ring
  apply le_antisymm
  · have hle : (limsup g atTop - b) / a ≤ limsup f atTop := by
      apply le_limsup_of_le hfu
      intro c hc
      exact le_of_tendsto hft (htt.eventually hc)
    have h := (div_le_iff₀ ha).mp hle
    linarith
  · apply le_limsup_of_le hgu
    intro c hc
    exact le_of_tendsto hgs (hst.eventually hc)

/-- Uniform upper bound on the truncated correlation kernel. -/
theorem chiT_le_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) : chiT β r T ≤ 1 := by
  have hq0 := weight_nonneg hβ0 hβ1 T 0
  have hq1 : weight β T 0 ≤ 1 := by
    rw [weight_zero_right]; exact retProd_le_one hβ0 hβ1 _ _
  have h := chiT_le_one_sub_weight_zero_sq hβ0 hβ1 hr0 hr1 T
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]

/-- E.7: the full and truncated kernels have equal limsups if the initial weight vanishes. -/
theorem chiStar_limsup_eq_chiT {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0)) :
    limsup (chiStar β r) atTop = limsup (chiT β r) atTop := by
  have he := chiStar_sub_chiT_tendsto_zero hβ0 hβ1 hr0 hr1 hvan
  have h := limsup_affine_vanishing_error (chiT β r) (chiStar β r) (a := 1) (b := 0)
    zero_lt_one ⟨0, 1, fun T => ⟨chiT_nonneg hβ0 hβ1 hr0 T, chiT_le_one hβ0 hβ1 hr0 hr1 T⟩⟩
    ⟨0, 1, fun T => ⟨chiStar_nonneg hβ0 hβ1 hr0 T, chiStar_le_one hβ0 hβ1 hr0 hr1 T⟩⟩
    (by simpa using he)
  simpa using h

end

end EMA
