/-
Intermediate expressions in the proofs of `lem:temporal_correlation_kernel` and
`lem:response_mass` (appendix E).

* `chiT_separated_diagonal` : "Separating the diagonal gives"
  `χ_T = (1-β)² (∑_{s=0}^{T-1} β^{2s} + 2∑_{j=1}^{T-1} (βr)^j ∑_{s=0}^{T-1-j} β^{2s})`.
* `response_first_mass_middle` : the middle expression of `eq:response_first_mass`,
  `∑_{k=0}^{T-1} h_k = ∑_{t=1}^T q_{T,t} ∑_{j=0}^{t-1} r^j`, for all real `β, r`.
* `chi_double_hasSum`, `chi_double_series` : the monotone-convergence double-series value
  `χ(β,r) = (1-β)² ∑_{s,t≥0} β^{s+t} r^{|s-t|} = (1-β)²/(1-β²)(1 + 2∑_{j≥1}(βr)^j)`.
-/
import EMA.Generalization.ResponseMass

namespace EMA

open Finset

noncomputable section

/-- Separated-diagonal form of `χ_T(β,r)` (first line of the proof of
`lem:temporal_correlation_kernel`), for `β² ≠ 1` (in particular `0 < β < 1`) and any real `r`.
The inner sum `∑_{s=0}^{T-1-j}` is `range (T - j)`, and `∑_{j=1}^{T-1}` is `Ico 1 T`. -/
theorem chiT_separated_diagonal {β : ℝ} (hβ1 : β ≠ 1) (hβ2 : 1 + β ≠ 0) (r : ℝ) (T : ℕ) :
    chiT β r T = (1 - β) ^ 2 * (∑ s ∈ range T, β ^ (2 * s)
      + 2 * ∑ j ∈ Ico 1 T, (β * r) ^ j * ∑ s ∈ range (T - j), β ^ (2 * s)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hsq : β ^ 2 ≠ 1 := by
    intro h
    have : (1 - β) * (1 + β) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 h'
    · exact hβ2 h'
  have hsq' : 1 - β ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hsq)
  have hG : ∀ n : ℕ, ∑ s ∈ range n, β ^ (2 * s) = (1 - β ^ (2 * n)) / (1 - β ^ 2) := by
    intro n
    simp_rw [pow_mul]
    rw [geom_sum_eq hsq, div_eq_div_iff (sub_ne_zero.mpr hsq) hsq']
    ring
  simp_rw [hG]
  have hsum : ∑ j ∈ Ico 1 T, (β * r) ^ j * ((1 - β ^ (2 * (T - j))) / (1 - β ^ 2))
      = (∑ j ∈ Ico 1 T, (β * r) ^ j * (1 - β ^ (2 * (T - j)))) / (1 - β ^ 2) := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [hsum, chiT_closed_form β r hβ2 T]
  have hfac : (1 - β ^ 2) = (1 - β) * (1 + β) := by ring
  rw [hfac]
  field_simp

/-- Middle expression of `eq:response_first_mass`:
`∑_{k=0}^{T-1} h_k = ∑_{t=1}^T q_{T,t} ∑_{j=0}^{t-1} r^j`, for all real `β`, `r` and `T ≥ 0`
(`T = 0`: both sides are empty sums). -/
theorem response_first_mass_middle (β r : ℝ) (T : ℕ) :
    ∑ k ∈ range T, responseKernel β r k
      = ∑ t ∈ Icc 1 T, weight β T t * ∑ j ∈ range t, r ^ j := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hL : ∑ k ∈ range (T + 1), responseKernel β r k
        = β * ∑ k ∈ range T, responseKernel β r k + (1 - β) * ∑ j ∈ range (T + 1), r ^ j := by
      rw [sum_range_succ', responseKernel_zero, sum_range_succ' (fun j : ℕ => r ^ j)]
      simp_rw [responseKernel_succ]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      ring
    have hR : ∑ t ∈ Icc 1 (T + 1), weight β (T + 1) t * ∑ j ∈ range t, r ^ j
        = β * ∑ t ∈ Icc 1 T, weight β T t * ∑ j ∈ range t, r ^ j
          + (1 - β) * ∑ j ∈ range (T + 1), r ^ j := by
      have hterm : ∀ t ∈ Icc 1 T, weight β (T + 1) t * ∑ j ∈ range t, r ^ j
          = β * (weight β T t * ∑ j ∈ range t, r ^ j) := fun t ht => by
        rw [weight_succ_of_le β (mem_Icc.mp ht).2]; ring
      rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1), weight_succ_self, sum_congr rfl hterm, ← mul_sum]
    rw [hL, hR, ih]

open Filter Topology

/-- The square partial sums of the double series are `χ_T`:
`∑_{(s,t) ∈ {0..T-1}²} (1-β)² β^{s+t} r^{|s-t|} = χ_T(β,r)`, for all real `β, r`, `T ≥ 0`. -/
theorem chiT_eq_sum_square (β r : ℝ) (T : ℕ) :
    ∑ p ∈ range T ×ˢ range T,
        (1 - β) ^ 2 * (β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2)))
      = chiT β r T := by
  rw [sum_product, chiT, mul_sum]
  exact sum_congr rfl fun s _ => by rw [mul_sum]

/-- Monotone-convergence step of the proof of `lem:temporal_correlation_kernel`
(`0 < β < 1`, `r ∈ [0,1]`): the nonnegative double series over `(s,t) ∈ ℕ × ℕ`
of `(1-β)² β^{s+t} r^{|s-t|}` is (unconditionally) summable with sum `χ(β,r)`. -/
theorem chi_double_hasSum {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun p : ℕ × ℕ =>
      (1 - β) ^ 2 * (β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2)))) (chiLim β r) := by
  set f := fun p : ℕ × ℕ =>
    (1 - β) ^ 2 * (β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2))) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hβ0.le _) (pow_nonneg hr0 _))
  set g : ℕ → Finset (ℕ × ℕ) := fun T => range T ×ˢ range T with hg
  have hgmono : Monotone g := fun a b hab =>
    product_subset_product (range_mono hab) (range_mono hab)
  have hgtend : Tendsto g atTop atTop := by
    refine tendsto_atTop_finset_of_monotone hgmono fun p => ⟨max p.1 p.2 + 1, ?_⟩
    simp only [hg, mem_product, mem_range]
    omega
  have hsumg : ∀ T, ∑ p ∈ g T, f p = chiT β r T := fun T => chiT_eq_sum_square β r T
  have hlim := chiT_tendsto hβ0 hβ1 hr0 hr1
  have hchimono : Monotone (chiT β r) := fun a b hab => by
    rw [← hsumg, ← hsumg]
    exact sum_le_sum_of_subset_of_nonneg (hgmono hab) fun p _ _ => hf0 p
  have hle : ∀ T, chiT β r T ≤ chiLim β r := fun T => hchimono.ge_of_tendsto hlim T
  have hs : Summable f := by
    refine summable_of_sum_le (c := chiLim β r) (fun p => hf0 p) fun u => ?_
    obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp hgtend u
    calc ∑ p ∈ u, f p ≤ ∑ p ∈ g T, f p :=
          sum_le_sum_of_subset_of_nonneg (hT T le_rfl) fun p _ _ => hf0 p
      _ ≤ chiLim β r := by rw [hsumg]; exact hle T
  have h2 : Tendsto (fun T => ∑ p ∈ g T, f p) atTop (𝓝 (∑' p, f p)) := hs.hasSum.comp hgtend
  simp_rw [hsumg] at h2
  rw [tendsto_nhds_unique hlim h2]
  exact hs.hasSum

/-- The double-series value in the proof of `lem:temporal_correlation_kernel`
(`0 < β < 1`, `r ∈ [0,1]`):
`χ(β,r) = (1-β)² ∑_{s,t≥0} β^{s+t} r^{|s-t|} = (1-β)²/(1-β²) (1 + 2∑_{j≥1} (βr)^j)`.
Clauses: (1) the double series `∑_{s,t ≥ 0} β^{s+t} r^{|s-t|}` over `ℕ × ℕ` is summable and
`(1-β)²` times its sum is `χ(β,r)`; (2) `∑_{j≥1} (βr)^j` (indexed as `j+1`, `j ≥ 0`) converges
to `βr/(1-βr)`; (3) `χ(β,r) = (1-β)²/(1-β²) (1 + 2∑_{j≥1} (βr)^j)`. -/
theorem chi_double_series {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (Summable (fun p : ℕ × ℕ => β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2))) ∧
      (1 - β) ^ 2 * ∑' p : ℕ × ℕ, β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2))
        = chiLim β r) ∧
    HasSum (fun j : ℕ => (β * r) ^ (j + 1)) (β * r / (1 - β * r)) ∧
    chiLim β r = (1 - β) ^ 2 / (1 - β ^ 2) * (1 + 2 * ∑' j : ℕ, (β * r) ^ (j + 1)) := by
  have hc : (1 - β) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have hH := (chi_double_hasSum hβ0 hβ1 hr0 hr1).div_const ((1 - β) ^ 2)
  have hfun : (fun p : ℕ × ℕ =>
      (1 - β) ^ 2 * (β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2))) / (1 - β) ^ 2)
      = fun p : ℕ × ℕ => β ^ (p.1 + p.2) * r ^ (Int.natAbs ((p.1 : ℤ) - p.2)) := by
    funext p; field_simp
  rw [hfun] at hH
  have hβr0 : 0 ≤ β * r := mul_nonneg hβ0.le hr0
  have hβr1 : β * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hβ0.le hr1) hβ1
  have h1 : HasSum (fun j : ℕ => (β * r) ^ (j + 1)) (β * r / (1 - β * r)) := by
    have := (hasSum_geometric_of_lt_one hβr0 hβr1).mul_left (β * r)
    simp only [← pow_succ'] at this
    rwa [div_eq_mul_inv]
  refine ⟨⟨hH.summable, ?_⟩, h1, ?_⟩
  · rw [hH.tsum_eq]; field_simp
  · rw [h1.tsum_eq, chiLim]
    have e1 : 1 - β * r ≠ 0 := by linarith
    have e2 : 1 + β ≠ 0 := by linarith
    have e3 : 1 - β ≠ 0 := by linarith
    have e4 : 1 - β ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring

end

end EMA
