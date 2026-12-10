/-
`lem:response_mass` (appendix E) and the finite-time facts from its proof.

`h_k = (1-β) ∑_{j=0}^k β^{k-j} r^j` (`eq:response_kernel`, `EMA.responseKernel`).

* `eq:response_mass`: for `0 < β < 1`, `0 ≤ r < 1`,
  `∑_{k≥0} h_k² = (1-β)(1+βr)/((1+β)(1-βr)(1-r²))` (`EMA.response_mass`, as a `HasSum`).
* Finite `h_k` closed forms: `h_k = (1-β)(β^{k+1}-r^{k+1})/(β-r)` for `β ≠ r`, and
  `h_k = (1-β)(k+1)β^k` for `β = r`.
* `eq:response_first_mass`: `∑_{k<T} h_k = (1 - ρ_T(r))/(1-r)`.
* `ρ_T(r)` closed forms.
* `eq:response_mass_finite`, and its `β = r` extension.
* `eq:response_mass_upper`.

The proof of `eq:response_mass` does not reorder a double series (the paper uses Tonelli).
It uses the recursion `h_{k+1} = β h_k + (1-β) r^{k+1}` and solves two linear equations for
`∑ h_k²` and `∑ r^{k+1} h_k`. Both routes give the same value; the recursion route needs no case
split on `β = r`.
-/
import EMA.Generalization.TemporalKernel

namespace EMA

open Finset Filter Topology

noncomputable section

@[simp] lemma responseKernel_zero (β r : ℝ) : responseKernel β r 0 = 1 - β := by
  simp [responseKernel]

/-- `h_{k+1} = β h_k + (1-β) r^{k+1}`. -/
lemma responseKernel_succ (β r : ℝ) (k : ℕ) :
    responseKernel β r (k + 1) = β * responseKernel β r k + (1 - β) * r ^ (k + 1) := by
  unfold responseKernel
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add, mul_sum, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show k + 1 - j = (k - j) + 1 by have := mem_range.mp hj; omega, pow_succ]
  ring

lemma responseKernel_nonneg {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (k : ℕ) :
    0 ≤ responseKernel β r k :=
  mul_nonneg (by linarith) (sum_nonneg fun _ _ => by positivity)

lemma responseKernel_le_one {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) : responseKernel β r k ≤ 1 := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [responseKernel_succ]
    have : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith

/-- Finite closed form for `β ≠ r`: `h_k = (1-β)(β^{k+1}-r^{k+1})/(β-r)`. -/
theorem responseKernel_eq_of_ne {β r : ℝ} (h : β ≠ r) (k : ℕ) :
    responseKernel β r k = (1 - β) * (β ^ (k + 1) - r ^ (k + 1)) / (β - r) := by
  have hne : β - r ≠ 0 := sub_ne_zero.mpr h
  have hg := geom_sum₂_mul r β (k + 1)
  have hsum : ∑ j ∈ range (k + 1), β ^ (k - j) * r ^ j
      = ∑ i ∈ range (k + 1), r ^ i * β ^ (k + 1 - 1 - i) :=
    sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel, mul_comm]
  unfold responseKernel
  rw [hsum, eq_div_iff hne]
  linear_combination (-(1 - β)) * hg

/-- Finite closed form for `β = r`: `h_k = (1-β)(k+1)β^k`. -/
theorem responseKernel_self (β : ℝ) (k : ℕ) :
    responseKernel β β k = (1 - β) * (k + 1) * β ^ k := by
  unfold responseKernel
  rw [sum_congr rfl fun j hj => (show β ^ (k - j) * β ^ j = β ^ k by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hj))])]
  simp; ring

/-- `ρ_{T+1}(r) = β ρ_T(r) + (1-β) r^{T+1}`. -/
lemma rhoT_succ (β r : ℝ) (T : ℕ) :
    rhoT β r (T + 1) = β * rhoT β r T + (1 - β) * r ^ (T + 1) := by
  unfold rhoT
  rw [sum_range_succ, weight_succ_self, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))]
  ring

lemma rhoT_nonneg {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (T : ℕ) :
    0 ≤ rhoT β r T :=
  sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 T t) (pow_nonneg hr0 t)

/-- Partial-sum recursion `∑_{k<T+1} h_k = β ∑_{k<T} h_k + (1-β) ∑_{k<T+1} r^k`. -/
private lemma responseKernel_partial_succ (β r : ℝ) (T : ℕ) :
    ∑ k ∈ range (T + 1), responseKernel β r k
      = β * ∑ k ∈ range T, responseKernel β r k + (1 - β) * ∑ k ∈ range (T + 1), r ^ k := by
  rw [sum_range_succ', sum_range_succ' (fun k => r ^ k)]
  simp_rw [responseKernel_succ]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, responseKernel_zero, pow_zero]
  ring

/-- `eq:response_first_mass`, multiplied out: `(1-r) ∑_{k<T} h_k = 1 - ρ_T(r)`, for all real `β, r`. -/
theorem response_first_mass_mul (β r : ℝ) (T : ℕ) :
    (1 - r) * ∑ k ∈ range T, responseKernel β r k = 1 - rhoT β r T := by
  induction T with
  | zero => simp [rhoT]
  | succ T ih =>
    rw [responseKernel_partial_succ, rhoT_succ, mul_add, ← mul_assoc, mul_comm (1 - r) β,
      mul_assoc, ih, mul_left_comm, mul_neg_geom_sum]
    ring

/-- `eq:response_first_mass`: `∑_{k<T} h_k = (1 - ρ_T(r))/(1-r)` for `r ≠ 1`. -/
theorem response_first_mass {β r : ℝ} (hr : r ≠ 1) (T : ℕ) :
    ∑ k ∈ range T, responseKernel β r k = (1 - rhoT β r T) / (1 - r) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hr)), mul_comm]
  exact response_first_mass_mul β r T

/-- `ρ_T(r) = β^T + (1-β) r (β^T - r^T)/(β - r)` for `β ≠ r`. -/
theorem rhoT_eq_of_ne {β r : ℝ} (h : β ≠ r) (T : ℕ) :
    rhoT β r T = β ^ T + (1 - β) * r * (β ^ T - r ^ T) / (β - r) := by
  have hne : β - r ≠ 0 := sub_ne_zero.mpr h
  have hg := geom_sum₂_mul r β T
  have hρ : rhoT β r T = β ^ T + (1 - β) * r * ∑ i ∈ range T, r ^ i * β ^ (T - 1 - i) := by
    unfold rhoT
    rw [sum_range_succ', weight_zero_right, pow_zero, mul_one, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [weight_of_pos (Nat.succ_ne_zero i), show T - (i + 1) = T - 1 - i by omega, pow_succ]
    ring
  rw [hρ, add_div' _ _ _ hne, eq_div_iff hne]
  linear_combination (-(1 - β) * r) * hg

/-- `ρ_T(β) = β^T (1 + T(1-β))`. -/
theorem rhoT_self (β : ℝ) (T : ℕ) : rhoT β β T = β ^ T * (1 + T * (1 - β)) := by
  unfold rhoT
  rw [sum_range_succ', weight_zero_right, pow_zero, mul_one]
  rw [sum_congr rfl fun i hi => (show weight β T (i + 1) * β ^ (i + 1) = (1 - β) * β ^ T by
    rw [weight_of_pos (Nat.succ_ne_zero i), mul_assoc, ← pow_add,
      Nat.sub_add_cancel (mem_range.mp hi)])]
  simp; ring

/-- Partial sums of `h` are bounded by `1/(1-r)`. -/
lemma responseKernel_partial_le {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (T : ℕ) : ∑ k ∈ range T, responseKernel β r k ≤ (1 - r)⁻¹ := by
  rw [response_first_mass hr1.ne, div_eq_mul_inv]
  have := rhoT_nonneg hβ0 hβ1 hr0 T
  have : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
  nlinarith

lemma summable_responseKernel {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable (responseKernel β r) :=
  summable_of_sum_range_le (responseKernel_nonneg hβ0 hβ1 hr0)
    (responseKernel_partial_le hβ0 hβ1 hr0 hr1)

lemma summable_responseKernel_sq {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable fun k => responseKernel β r k ^ 2 := by
  refine (summable_responseKernel hβ0 hβ1 hr0 hr1).of_nonneg_of_le (fun k => sq_nonneg _)
    fun k => ?_
  have h0 := responseKernel_nonneg hβ0 hβ1 hr0 k
  have h1 := responseKernel_le_one hβ0 hβ1 hr0 hr1.le k
  nlinarith

/-- The limiting second mass `(1-β)(1+βr)/((1+β)(1-βr)(1-r²))`. -/
def responseMass (β r : ℝ) : ℝ := (1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r) * (1 - r ^ 2))

/-- `eq:response_mass`: for `0 < β < 1` and `0 ≤ r < 1` (including `r = 0` and `r = β`),
`∑_{k≥0} h_k² = (1-β)(1+βr)/((1+β)(1-βr)(1-r²))`. -/
theorem response_mass {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k => responseKernel β r k ^ 2)
      ((1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r) * (1 - r ^ 2))) := by
  have hs1 := summable_responseKernel hβ0.le hβ1.le hr0 hr1
  have hs2 := summable_responseKernel_sq hβ0.le hβ1.le hr0 hr1
  have hs3 : Summable fun k => r ^ (k + 1) * responseKernel β r k := by
    refine hs1.of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg hr0 _) (responseKernel_nonneg hβ0.le hβ1.le hr0 k))
      fun k => ?_
    have := responseKernel_nonneg hβ0.le hβ1.le hr0 k
    have : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
    nlinarith
  set S := ∑' k, responseKernel β r k ^ 2 with hSdef
  set P := ∑' k, r ^ (k + 1) * responseKernel β r k with hPdef
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr21 : r ^ 2 < 1 := by nlinarith
  -- `∑ (r²)^{k+1} = r²/(1-r²)`
  have hgeo : HasSum (fun k : ℕ => (r ^ 2) ^ (k + 1)) (r ^ 2 * (1 - r ^ 2)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hr2 hr21).mul_left (r ^ 2)
    simpa [pow_succ, mul_comm] using this
  -- equation for `P`
  have hP : P - r * (1 - β) = β * r * P + (1 - β) * r * (r ^ 2 * (1 - r ^ 2)⁻¹) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hs3.hasSum
    have hrhs := (hs3.hasSum.mul_left (β * r)).add (hgeo.mul_left ((1 - β) * r))
    simp only [sum_range_one, zero_add, pow_one, responseKernel_zero] at hshift
    refine hshift.unique (hrhs.congr_fun fun k => ?_)
    simp only [responseKernel_succ]
    ring
  -- equation for `S`
  have hS : S - (1 - β) ^ 2 = β ^ 2 * S + 2 * β * (1 - β) * P
      + (1 - β) ^ 2 * (r ^ 2 * (1 - r ^ 2)⁻¹) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hs2.hasSum
    have hrhs := ((hs2.hasSum.mul_left (β ^ 2)).add (hs3.hasSum.mul_left (2 * β * (1 - β)))).add
      (hgeo.mul_left ((1 - β) ^ 2))
    simp only [sum_range_one, responseKernel_zero] at hshift
    refine hshift.unique (hrhs.congr_fun fun k => ?_)
    simp only [responseKernel_succ]
    ring
  have h1 : 1 - r ^ 2 ≠ 0 := by linarith
  have h2 : 1 - β * r ≠ 0 := by nlinarith
  have h3 : 1 + β ≠ 0 := by linarith
  have h4 : 1 - β ≠ 0 := by linarith
  have hPval : P = (1 - β) * r / ((1 - r ^ 2) * (1 - β * r)) := by
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    field_simp at hP
    linear_combination hP
  have hSval : S = (1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r) * (1 - r ^ 2)) := by
    rw [hPval] at hS
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h3 h2) h1)]
    field_simp at hS
    have hz : (1 - β) * (S * ((1 + β) * (1 - β * r) * (1 - r ^ 2)) - (1 - β) * (1 + β * r)) = 0 := by
      linear_combination hS
    have := (mul_eq_zero.mp hz).resolve_left h4
    linarith
  rw [← hSval]
  exact hs2.hasSum

/-- `∑ (x)^{k+1}` over `k < T`: `x(1 - x^T)/(1-x)` for `x ≠ 1`. -/
private lemma geom_shift_sum {x : ℝ} (hx : x ≠ 1) (T : ℕ) :
    ∑ k ∈ range T, x ^ (k + 1) = x * (1 - x ^ T) / (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [eq_div_iff h1x]
  simp_rw [pow_succ]
  rw [← sum_mul, mul_comm, ← mul_assoc, mul_neg_geom_sum]
  ring

/-- `eq:response_mass_finite`: for `β ≠ r` with `β², r², βr ≠ 1` (all true when
`0 < β < 1` and `0 ≤ r < 1`),
`∑_{k<T} h_k² = (1-β)²/(β-r)² (β²(1-β^{2T})/(1-β²) + r²(1-r^{2T})/(1-r²) - 2βr(1-(βr)^T)/(1-βr))`. -/
theorem response_mass_finite {β r : ℝ} (h : β ≠ r) (hβ : β ^ 2 ≠ 1) (hr : r ^ 2 ≠ 1)
    (hβr : β * r ≠ 1) (T : ℕ) :
    ∑ k ∈ range T, responseKernel β r k ^ 2
      = (1 - β) ^ 2 / (β - r) ^ 2 * (β ^ 2 * (1 - β ^ (2 * T)) / (1 - β ^ 2)
        + r ^ 2 * (1 - r ^ (2 * T)) / (1 - r ^ 2) - 2 * β * r * (1 - (β * r) ^ T) / (1 - β * r)) := by
  have hne : β - r ≠ 0 := sub_ne_zero.mpr h
  have hpt : ∀ k, responseKernel β r k ^ 2 = (1 - β) ^ 2 / (β - r) ^ 2 *
      ((β ^ 2) ^ (k + 1) + (r ^ 2) ^ (k + 1) - 2 * (β * r) ^ (k + 1)) := by
    intro k
    rw [responseKernel_eq_of_ne h]
    field_simp
    ring
  simp_rw [hpt]
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, geom_shift_sum hβ,
    geom_shift_sum hr, geom_shift_sum hβr, pow_mul, pow_mul]
  ring

/-- The `β = r` extension of `eq:response_mass_finite`:
`∑_{k<T} h_k² = (1-β)² ∑_{k<T} (k+1)² β^{2k}`. -/
theorem response_mass_finite_self (β : ℝ) (T : ℕ) :
    ∑ k ∈ range T, responseKernel β β k ^ 2
      = (1 - β) ^ 2 * ∑ k ∈ range T, ((k : ℝ) + 1) ^ 2 * β ^ (2 * k) := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [responseKernel_self, pow_mul]
  ring

/-- `eq:response_mass_upper`: for `0 < β < 1`, `0 ≤ r < 1` and every `T`,
`∑_{k<T} h_k² ≤ χ(β,r)/(1-r²) ≤ min{1/(1-r²), (1-β)/(1-r)²}`, together with `χ(β,r) ≤ 1`. -/
theorem response_mass_upper {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (T : ℕ) :
    ∑ k ∈ range T, responseKernel β r k ^ 2 ≤ chiLim β r / (1 - r ^ 2) ∧
      chiLim β r ≤ 1 ∧
      chiLim β r / (1 - r ^ 2) ≤ min (1 / (1 - r ^ 2)) ((1 - β) / (1 - r) ^ 2) := by
  have hmass := response_mass hβ0 hβ1 hr0 hr1
  have hval : chiLim β r / (1 - r ^ 2)
      = (1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r) * (1 - r ^ 2)) := by
    unfold chiLim; rw [div_div]
  have h1r : 0 < 1 - r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hβr : 0 < 1 - β * r := by nlinarith
  have hβp : 0 < 1 + β := by linarith
  have hchi : chiLim β r ≤ 1 := by
    unfold chiLim
    rw [div_le_one (by positivity)]
    nlinarith
  refine ⟨?_, hchi, ?_⟩
  · rw [hval, ← hmass.tsum_eq]
    exact hmass.summable.sum_le_tsum _ (fun k _ => sq_nonneg _)
  · refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_right hchi h1r2.le
    · rw [hval, div_le_div_iff₀ (by positivity) (by positivity)]
      have e : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [e]
      have : 0 < 1 - β := by linarith
      have key : (1 + β * r) * (1 - r) ≤ (1 + β) * (1 - β * r) * (1 + r) := by
        have hb2 : 0 ≤ 1 - β ^ 2 := by nlinarith
        have : (1 + β) * (1 - β * r) * (1 + r) - (1 + β * r) * (1 - r)
            = r * (1 - r) + β * (1 - r) + r * (1 + r) * (1 - β ^ 2) := by ring
        have : 0 ≤ r * (1 - r) + β * (1 - r) + r * (1 + r) * (1 - β ^ 2) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left key (show 0 ≤ (1 - β) * (1 - r) by positivity)
      nlinarith

private lemma comparison_middle (β r : ℝ) (T : ℕ) :
    (1 - β) * ∑ k ∈ range T, ∑ j ∈ range (k + 1), β ^ (k - j) * r ^ (2 * j)
      = ∑ j ∈ range T, (1 - β ^ (T - j)) * r ^ (2 * j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : ∑ j ∈ range (T + 1), (1 - β ^ (T + 1 - j)) * r ^ (2 * j)
        = ∑ j ∈ range T, (1 - β ^ (T - j)) * r ^ (2 * j)
          + (1 - β) * ∑ j ∈ range (T + 1), β ^ (T - j) * r ^ (2 * j) := by
      rw [sum_range_succ, sum_range_succ (fun j => β ^ (T - j) * r ^ (2 * j)), mul_add, mul_sum,
        ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        rw [show T + 1 - j = (T - j) + 1 by have := mem_range.mp hj; omega, pow_succ]
        ring
      · rw [show T + 1 - T = 1 by omega, Nat.sub_self]; ring
    rw [h1]

/-- `eq:finite_response_comparison`: for `0 ≤ β ≤ 1`, `0 ≤ r < 1` and every `T`,
`∑_{k<T} h_k² ≤ (1-β) ∑_{k<T} ∑_{j≤k} β^{k-j} r^{2j} = ∑_{j<T} (1-β^{T-j}) r^{2j} ≤ (1-r^{2T})/(1-r²)`.
The first inequality is the weighted Cauchy–Schwarz (Jensen) step of the paper. -/
theorem finite_response_comparison {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (T : ℕ) :
    ∑ k ∈ range T, responseKernel β r k ^ 2
        ≤ (1 - β) * ∑ k ∈ range T, ∑ j ∈ range (k + 1), β ^ (k - j) * r ^ (2 * j) ∧
      (1 - β) * ∑ k ∈ range T, ∑ j ∈ range (k + 1), β ^ (k - j) * r ^ (2 * j)
        = ∑ j ∈ range T, (1 - β ^ (T - j)) * r ^ (2 * j) ∧
      ∑ j ∈ range T, (1 - β ^ (T - j)) * r ^ (2 * j) ≤ (1 - r ^ (2 * T)) / (1 - r ^ 2) := by
  refine ⟨?_, comparison_middle β r T, ?_⟩
  · rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    -- weights `w_j = (1-β) β^{k-j}` with total mass `1 - β^{k+1} ≤ 1`
    have hw : ∀ j ∈ range (k + 1), 0 ≤ (1 - β) * β ^ (k - j) := fun j _ =>
      mul_nonneg (by linarith) (pow_nonneg hβ0 _)
    have hmass : ∑ j ∈ range (k + 1), (1 - β) * β ^ (k - j) ≤ 1 := by
      have := mul_neg_geom_sum β (k + 1)
      rw [← sum_range_reflect (fun j => (1 - β) * β ^ (k - j)), ← mul_sum]
      calc (1 - β) * ∑ j ∈ range (k + 1), β ^ (k - (k + 1 - 1 - j))
          = (1 - β) * ∑ j ∈ range (k + 1), β ^ j := by
            congr 1
            refine sum_congr rfl fun j hj => ?_
            rw [show k - (k + 1 - 1 - j) = j by have := mem_range.mp hj; omega]
        _ ≤ 1 := by rw [this]; linarith [pow_nonneg hβ0 (k + 1)]
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (k + 1))
      (r := fun j => (1 - β) * β ^ (k - j) * r ^ j) (f := fun j => (1 - β) * β ^ (k - j))
      (g := fun j => (1 - β) * β ^ (k - j) * r ^ (2 * j)) hw
      (fun j hj => mul_nonneg (hw j hj) (pow_nonneg hr0 _))
      (fun j _ => le_of_eq (by rw [mul_comm 2 j, pow_mul]; ring))
    have hg0 : 0 ≤ ∑ j ∈ range (k + 1), (1 - β) * β ^ (k - j) * r ^ (2 * j) :=
      sum_nonneg fun j hj => mul_nonneg (hw j hj) (pow_nonneg hr0 _)
    calc responseKernel β r k ^ 2
        = (∑ j ∈ range (k + 1), (1 - β) * β ^ (k - j) * r ^ j) ^ 2 := by
          rw [responseKernel, mul_sum]; simp_rw [mul_assoc]
      _ ≤ (∑ j ∈ range (k + 1), (1 - β) * β ^ (k - j))
            * ∑ j ∈ range (k + 1), (1 - β) * β ^ (k - j) * r ^ (2 * j) := hcs
      _ ≤ 1 * ∑ j ∈ range (k + 1), (1 - β) * β ^ (k - j) * r ^ (2 * j) :=
          mul_le_mul_of_nonneg_right hmass hg0
      _ = (1 - β) * ∑ j ∈ range (k + 1), β ^ (k - j) * r ^ (2 * j) := by
          rw [one_mul, mul_sum]; simp_rw [mul_assoc]
  · have hr2 : r ^ 2 < 1 := by nlinarith
    have hgeo := mul_neg_geom_sum (r ^ 2) T
    rw [le_div_iff₀ (by linarith), pow_mul, ← hgeo, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine sum_le_sum fun j _ => ?_
    rw [pow_mul]
    have := pow_nonneg hβ0 (T - j)
    nlinarith [pow_nonneg (sq_nonneg r) j]

/-- `lem:response_mass`, as stated: `∑_{k≥0} h_k² = (1-β)(1+βr)/((1+β)(1-βr)(1-r²))`,
including convergence, for `0 < β < 1` and `0 ≤ r < 1`. -/
theorem response_mass_tsum {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k => responseKernel β r k ^ 2) ∧
      ∑' k, responseKernel β r k ^ 2 = responseMass β r :=
  ⟨(response_mass hβ0 hβ1 hr0 hr1).summable, (response_mass hβ0 hβ1 hr0 hr1).tsum_eq⟩

end

end EMA
