/-
`lem:response_mass` (appendix E) for general schedules `β : ℕ → ℝ`.

`H_{T,s}(r) = ∑_{t=s+1}^T q_{T,t} r^{t-1-s}` (`eq:response_kernel`, `EMA.responseKernel`).

* `response_first_mass` : `∑_{s<T} H_{T,s}(r) = (1 - ρ_T(r)) / (1 - r)`.
* `response_mass_finite` (`eq:response_mass_finite`) :
  `∑_{s<T} H_{T,s}(r)² = (χ_T(r) - (ρ_T(r) - q_{T,0})²) / (1 - r²)`.
* `response_mass_weight_sq`, `response_mass_horizon`, `response_mass_upper`
  (`eq:response_mass_upper`) :
  `∑_{s<T} H_{T,s}(r)² ≤ min { (1 - r^{2T}) / (1 - r²), q_T^{(2)} / (1 - r)² }`.
* `response_first_mass_tendsto`, `response_mass_tendsto` : asymptotic limits when `β_{0:T} → 0`.
-/
import EMA.Generalization.CorrelationKernel

namespace EMA

open Finset Filter Topology

noncomputable section

lemma responseKernel_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (T s : ℕ) :
    0 ≤ responseKernel β r T s :=
  sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 T t) (pow_nonneg hr _)

private lemma rho_pos_sum (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, weight β T t * r ^ t = rhoT β r T - weight β T 0 := by
  rw [sum_Icc_one_eq_sum_range (fun t => weight β T t * r ^ t) T]
  unfold rhoT
  rw [sum_range_succ', pow_zero, mul_one]
  ring

private lemma response_swap (f : ℕ → ℕ → ℝ) (T : ℕ) :
    ∑ s ∈ range T, ∑ t ∈ Icc (s + 1) T, f s t = ∑ t ∈ Icc 1 T, ∑ s ∈ range t, f s t := by
  refine Finset.sum_comm' fun s t => ?_
  simp only [mem_range, mem_Icc]
  omega

private lemma geom_reverse (r : ℝ) (t : ℕ) :
    (1 - r) * ∑ s ∈ range t, r ^ (t - 1 - s) = 1 - r ^ t := by
  rw [sum_range_reflect (fun s => r ^ s) t, mul_neg_geom_sum]

/-- Exact first response mass in denominator-free form:
`(1 - r) ∑_{s<T} H_{T,s}(r) = 1 - ρ_T(r)`. -/
theorem response_first_mass_mul (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    (1 - r) * ∑ s ∈ range T, responseKernel β r T s = 1 - rhoT β r T := by
  unfold responseKernel
  rw [response_swap, mul_sum]
  have hfactor : ∀ t : ℕ,
      (∑ s ∈ range t, weight β T t * r ^ (t - 1 - s))
        = weight β T t * ∑ s ∈ range t, r ^ (t - 1 - s) := fun t => by rw [mul_sum]
  simp_rw [hfactor]
  calc ∑ t ∈ Icc 1 T, (1 - r) * (weight β T t * ∑ s ∈ range t, r ^ (t - 1 - s))
      = ∑ t ∈ Icc 1 T, weight β T t * (1 - r ^ t) := by
        refine sum_congr rfl fun t _ => ?_
        rw [mul_left_comm, geom_reverse]
    _ = 1 - rhoT β r T := by
        simp_rw [mul_sub, mul_one]
        rw [sum_sub_distrib, sum_weight_Icc_one, rho_pos_sum]
        ring

/-- `lem:response_mass`, exact first response mass:
`∑_{s<T} H_{T,s}(r) = (1 - ρ_T(r)) / (1 - r)` for `r ≠ 1`. -/
theorem response_first_mass (β : ℕ → ℝ) {r : ℝ} (hr : r ≠ 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s = (1 - rhoT β r T) / (1 - r) := by
  rw [eq_div_iff (sub_ne_zero.mpr hr.symm), mul_comm]
  exact response_first_mass_mul β r T

/-- Uniform upper bound on the first response mass: `∑_{s<T} H_{T,s}(r) ≤ (1 - r)⁻¹`. -/
lemma responseKernel_partial_le {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ≤ (1 - r)⁻¹ := by
  rw [response_first_mass β hr1.ne, div_eq_mul_inv]
  have h := rhoT_nonneg hβ0 hβ1 hr0 T
  have hp : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

private lemma pair_geom (r : ℝ) (i j : ℕ) :
    (1 - r ^ 2) * ∑ s ∈ range (min i j), r ^ (i - 1 - s) * r ^ (j - 1 - s)
      = r ^ (Int.natAbs ((i : ℤ) - j)) - r ^ i * r ^ j := by
  have hsum : ∑ s ∈ range (min i j), r ^ (i - 1 - s) * r ^ (j - 1 - s)
      = r ^ (Int.natAbs ((i : ℤ) - j)) * ∑ k ∈ range (min i j), (r ^ 2) ^ k := by
    rw [← sum_range_reflect (fun s => r ^ (i - 1 - s) * r ^ (j - 1 - s)), mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij] at hk' ⊢; omega
    · rw [min_eq_right hji] at hk' ⊢; omega
  have he : Int.natAbs ((i : ℤ) - j) + 2 * min i j = i + j := by
    rcases le_total i j with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  rw [hsum, mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one, ← pow_mul, ← pow_add, he, pow_add]

/-- Finite second mass in denominator-free form (valid for all real `r`). -/
theorem response_second_mass_mul (β : ℕ → ℝ) (r : ℝ) (T : ℕ) :
    (1 - r ^ 2) * ∑ s ∈ range T, responseKernel β r T s ^ 2
      = chiT β r T - (rhoT β r T - weight β T 0) ^ 2 := by
  classical
  have hexpand : ∀ s : ℕ, responseKernel β r T s ^ 2
      = ∑ i ∈ Icc (s + 1) T, ∑ j ∈ Icc (s + 1) T,
        (weight β T i * r ^ (i - 1 - s)) * (weight β T j * r ^ (j - 1 - s)) := by
    intro s; rw [responseKernel, sq, sum_mul_sum]
  simp_rw [hexpand]
  have hswap : (∑ s ∈ range T, ∑ i ∈ Icc (s + 1) T, ∑ j ∈ Icc (s + 1) T,
      (weight β T i * r ^ (i - 1 - s)) * (weight β T j * r ^ (j - 1 - s)))
      = ∑ i ∈ Icc 1 T, ∑ j ∈ Icc 1 T, ∑ s ∈ range (min i j),
        (weight β T i * r ^ (i - 1 - s)) * (weight β T j * r ^ (j - 1 - s)) := by
    rw [response_swap]
    refine sum_congr rfl fun i hi => ?_
    refine Finset.sum_comm' fun s j => ?_
    simp only [mem_range, mem_Icc, lt_min_iff]
    have hi' := mem_Icc.mp hi
    omega
  rw [hswap, mul_sum]
  simp_rw [mul_sum]
  have hp : ∀ i j : ℕ, (∑ s ∈ range (min i j), (1 - r ^ 2) *
      (weight β T i * r ^ (i - 1 - s) * (weight β T j * r ^ (j - 1 - s))))
      = weight β T i * weight β T j * (r ^ (Int.natAbs ((i : ℤ) - j)) - r ^ i * r ^ j) := by
    intro i j
    calc (∑ s ∈ range (min i j), (1 - r ^ 2) *
          (weight β T i * r ^ (i - 1 - s) * (weight β T j * r ^ (j - 1 - s))))
        = (weight β T i * weight β T j) *
            ((1 - r ^ 2) * ∑ s ∈ range (min i j), r ^ (i - 1 - s) * r ^ (j - 1 - s)) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun s _ => by ring
      _ = _ := by rw [pair_geom]
  simp_rw [hp, mul_sub, sum_sub_distrib]
  unfold chiT
  rw [← rho_pos_sum, sq, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- `eq:response_mass_finite`: exact finite second response mass. -/
theorem response_mass_finite (β : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ^ 2
      = (chiT β r T - (rhoT β r T - weight β T 0) ^ 2) / (1 - r ^ 2) := by
  rw [eq_div_iff (show 1 - r ^ 2 ≠ 0 by nlinarith), mul_comm]
  exact response_second_mass_mul β r T

private lemma geom_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s T : ℕ) :
    ∑ t ∈ Icc (s + 1) T, r ^ (t - 1 - s) ≤ (1 - r)⁻¹ := by
  have he : ∑ t ∈ Icc (s + 1) T, r ^ (t - 1 - s) = ∑ k ∈ range (T - s), r ^ k := by
    refine sum_bij (fun t _ => t - 1 - s) (fun t ht => ?_) (fun a ha b hb h => ?_)
      (fun k hk => ⟨s + 1 + k, ?_, by omega⟩) (fun _ _ => rfl)
    · simp only [mem_Icc, mem_range] at ht ⊢; omega
    · simp only [mem_Icc] at ha hb; omega
    · simp only [mem_range, mem_Icc] at hk ⊢; omega
  rw [he, ← one_div, le_div_iff₀ (sub_pos.mpr hr1), mul_comm, mul_neg_geom_sum]
  linarith [pow_nonneg hr0 (T - s)]

/-- `lem:response_mass`, Cauchy–Schwarz bound with squared history weight mass `q_T^{(2)}`. -/
theorem response_mass_weight_sq (β : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ^ 2 ≤ weightSqMass β T / (1 - r) ^ 2 := by
  have hp : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr1.le)
  have hrow : ∀ s : ℕ, responseKernel β r T s ^ 2
      ≤ (1 - r)⁻¹ * ∑ t ∈ Icc (s + 1) T, r ^ (t - 1 - s) * weight β T t ^ 2 := by
    intro s
    unfold responseKernel
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc (s + 1) T)
      (r := fun t => weight β T t * r ^ (t - 1 - s)) (f := fun t => r ^ (t - 1 - s))
      (g := fun t => r ^ (t - 1 - s) * weight β T t ^ 2)
      (fun t _ => pow_nonneg hr0 _) (fun t _ => mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _))
      (fun t _ => le_of_eq (by ring))
    exact hcs.trans (mul_le_mul_of_nonneg_right (geom_tail_le hr0 hr1 s T)
      (sum_nonneg fun t _ => mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _)))
  calc ∑ s ∈ range T, responseKernel β r T s ^ 2
      ≤ ∑ s ∈ range T, (1 - r)⁻¹ * ∑ t ∈ Icc (s + 1) T, r ^ (t - 1 - s) * weight β T t ^ 2 :=
        sum_le_sum fun s _ => hrow s
    _ = (1 - r)⁻¹ * ∑ t ∈ Icc 1 T, weight β T t ^ 2 * ∑ s ∈ range t, r ^ (t - 1 - s) := by
        rw [← mul_sum, response_swap]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring
    _ ≤ (1 - r)⁻¹ * ∑ t ∈ Icc 1 T, weight β T t ^ 2 * (1 - r)⁻¹ := by
        refine mul_le_mul_of_nonneg_left
          (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hp
        rw [← one_div, le_div_iff₀ (sub_pos.mpr hr1), mul_comm, geom_reverse]
        linarith [pow_nonneg hr0 t]
    _ = _ := by
        rw [weightSqMass, ← sum_mul, div_eq_mul_inv, ← inv_pow]
        ring

/-- `lem:response_mass`, Jensen horizon bound `(1 - r^{2T}) / (1 - r²)`. -/
theorem response_mass_horizon {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ^ 2 ≤ (1 - r ^ (2 * T)) / (1 - r ^ 2) := by
  have hq := weight_nonneg hβ0 hβ1 T
  have hrow : ∀ s ∈ range T, responseKernel β r T s ^ 2
      ≤ ∑ t ∈ Icc (s + 1) T, weight β T t * (r ^ 2) ^ (t - 1 - s) := by
    intro s _
    unfold responseKernel
    have hm : ∑ t ∈ Icc (s + 1) T, weight β T t ≤ 1 := by
      rw [← weight_sum β T]
      exact sum_le_sum_of_subset_of_nonneg
        (fun t ht => mem_range.mpr (by have := (mem_Icc.mp ht).2; omega)) (fun t _ _ => hq t)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc (s + 1) T)
      (r := fun t => weight β T t * r ^ (t - 1 - s)) (f := weight β T)
      (g := fun t => weight β T t * (r ^ 2) ^ (t - 1 - s)) (fun t _ => hq t)
      (fun t _ => mul_nonneg (hq t) (pow_nonneg (sq_nonneg r) _))
      (fun t _ => le_of_eq (by
        rw [← pow_mul r 2 (t - 1 - s), Nat.mul_comm 2 (t - 1 - s),
          pow_mul r (t - 1 - s) 2]
        ring))
    exact hcs.trans (by
      simpa using mul_le_mul_of_nonneg_right hm
        (sum_nonneg fun t _ => mul_nonneg (hq t) (pow_nonneg (sq_nonneg r) _)))
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  rw [le_div_iff₀ hr2]
  calc (∑ s ∈ range T, responseKernel β r T s ^ 2) * (1 - r ^ 2)
      ≤ (∑ s ∈ range T, ∑ t ∈ Icc (s + 1) T, weight β T t * (r ^ 2) ^ (t - 1 - s)) * (1 - r ^ 2) :=
        mul_le_mul_of_nonneg_right (sum_le_sum hrow) hr2.le
    _ = ∑ t ∈ Icc 1 T, weight β T t * (1 - (r ^ 2) ^ t) := by
        rw [response_swap, sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum, mul_assoc, mul_comm (∑ s ∈ range t, (r ^ 2) ^ (t - 1 - s)), geom_reverse]
    _ ≤ ∑ t ∈ Icc 1 T, weight β T t * (1 - r ^ (2 * T)) := by
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hq t)
        rw [pow_mul]
        exact sub_le_sub_left (pow_le_pow_of_le_one (sq_nonneg r) (by nlinarith) (mem_Icc.mp ht).2) 1
    _ ≤ 1 - r ^ (2 * T) := by
        rw [← sum_mul, sum_weight_Icc_one]
        have h : 0 ≤ 1 - r ^ (2 * T) := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
        simpa using mul_le_mul_of_nonneg_right (show 1 - weight β T 0 ≤ 1 by linarith [hq 0]) h

/-- `eq:response_mass_upper`: combined finite upper bound on `∑_{s<T} H_{T,s}(r)²`. -/
theorem response_mass_upper {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ s ∈ range T, responseKernel β r T s ^ 2
      ≤ min ((1 - r ^ (2 * T)) / (1 - r ^ 2)) (weightSqMass β T / (1 - r) ^ 2) :=
  le_min (response_mass_horizon hβ0 hβ1 hr0 hr1 T) (response_mass_weight_sq β hr0 hr1 T)

/-- `lem:response_mass` (asymptotic first mass): if `β_{0:T} → 0` and `r ∈ [0, 1)`,
then `∑_{s<T} H_{T,s}(r) → 1 / (1 - r)`. -/
theorem response_first_mass_tendsto {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ s ∈ range T, responseKernel β r T s) atTop (𝓝 (1 / (1 - r))) := by
  have hrho := rhoT_tendsto_zero hβ0 hβ1 hr0 hr1 hvan
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrho).div_const (1 - r)
  rw [sub_zero] at h
  exact h.congr fun T => (response_first_mass β hr1.ne T).symm

/-- `lem:response_mass` (asymptotic second mass): if `β_{0:T} → 0` and `χ_T(r) → L`,
then `∑_{s<T} H_{T,s}(r)² → L / (1 - r²)`. -/
theorem response_mass_tendsto {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1)
    {r L : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0))
    (hchi : Tendsto (chiT β r) atTop (𝓝 L)) :
    Tendsto (fun T => ∑ s ∈ range T, responseKernel β r T s ^ 2) atTop (𝓝 (L / (1 - r ^ 2))) := by
  have hrho := rhoT_tendsto_zero hβ0 hβ1 hr0 hr1 hvan
  have hq0 : Tendsto (fun T => weight β T 0) atTop (𝓝 0) :=
    hvan.congr fun T => (weight_zero_right β T).symm
  have hsq : Tendsto (fun T => (rhoT β r T - weight β T 0) ^ 2) atTop (𝓝 0) := by
    have hsub := hrho.sub hq0
    rw [sub_zero] at hsub
    simpa using hsub.pow 2
  have h := (hchi.sub hsq).div_const (1 - r ^ 2)
  rw [sub_zero] at h
  exact h.congr fun T => (response_mass_finite β hr0 hr1 T).symm

/-- E.9: explicit second-mass limit under a convergent schedule. -/
theorem response_mass_tendsto_chiLim {β : ℕ → ℝ} {b r : ℝ}
    (hβ0 : ∀ n, 0 < β n) (hβ1 : ∀ n, β n < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : Tendsto β atTop (𝓝 b)) :
    Tendsto (fun T => ∑ s ∈ range T, responseKernel β r T s ^ 2)
      atTop (𝓝 (chiLim b r / (1 - r ^ 2))) :=
  response_mass_tendsto hβ0 (fun n => (hβ1 n).le) hr0 hr1
    (retProd_tendsto_zero_of_beta_tendsto hb0 hb1 hb)
    (chiT_tendsto_chiLim hb0 hb1 hr0 hr1.le hb)

/-- E.9: for a vanishing initial weight, the second response mass differs
from `χ_T(r)/(1-r²)` by a term tending to zero, without assuming convergence of `χ_T`.
This is the asymptotic identity underlying the limsup statement. -/
theorem response_mass_sub_scaled_chiT_tendsto_zero {β : ℕ → ℝ}
    (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0)) :
    Tendsto (fun T => (∑ s ∈ range T, responseKernel β r T s ^ 2)
      - chiT β r T / (1 - r ^ 2)) atTop (𝓝 0) := by
  have hrho := rhoT_tendsto_zero hβ0 hβ1 hr0 hr1 hvan
  have hq0 : Tendsto (fun T => weight β T 0) atTop (𝓝 0) :=
    hvan.congr fun T => (weight_zero_right β T).symm
  have hsub := hrho.sub hq0
  rw [sub_zero] at hsub
  have hsq : Tendsto (fun T => (rhoT β r T - weight β T 0) ^ 2) atTop (𝓝 0) := by
    simpa using hsub.pow 2
  have h : Tendsto (fun T => -(rhoT β r T - weight β T 0) ^ 2 / (1 - r ^ 2))
      atTop (𝓝 0) := by
    simpa using hsq.neg.div_const (1 - r ^ 2)
  refine h.congr fun T => ?_
  rw [response_mass_finite β hr0 hr1 T]
  ring

/-- E.9, including nonconvergent schedules: the second response mass has
exactly the stated limsup when the initial weight vanishes. -/
theorem response_mass_limsup {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hvan : Tendsto (fun T => retProd β 0 T) atTop (𝓝 0)) :
    limsup (fun T => ∑ s ∈ range T, responseKernel β r T s ^ 2) atTop =
      limsup (chiT β r) atTop / (1 - r ^ 2) := by
  have hβ0' : ∀ t, 0 ≤ β t := fun t => (hβ0 t).le
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  have hg : ∀ T : ℕ, 0 ≤ ∑ s ∈ range T, responseKernel β r T s ^ 2 ∧
      ∑ s ∈ range T, responseKernel β r T s ^ 2 ≤ (1 - r ^ 2)⁻¹ := by
    intro T
    refine ⟨sum_nonneg fun s _ => sq_nonneg _, ?_⟩
    refine (response_mass_horizon hβ0' hβ1 hr0 hr1 T).trans ?_
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (2 * T)]) hd.le
  have h := limsup_affine_vanishing_error (chiT β r)
    (fun T => ∑ s ∈ range T, responseKernel β r T s ^ 2)
    (a := (1 - r ^ 2)⁻¹) (b := 0) (inv_pos.mpr hd)
    ⟨0, 1, fun T => ⟨chiT_nonneg hβ0' hβ1 hr0 T, chiT_le_one hβ0' hβ1 hr0 hr1.le T⟩⟩
    ⟨0, (1 - r ^ 2)⁻¹, hg⟩
    (by simpa [div_eq_mul_inv, mul_comm] using response_mass_sub_scaled_chiT_tendsto_zero hβ0 hβ1 hr0 hr1 hvan)
  simpa [div_eq_mul_inv, mul_comm] using h

end

end EMA
