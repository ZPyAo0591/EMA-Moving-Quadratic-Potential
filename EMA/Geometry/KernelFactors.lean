/-
Kernel entry sums, trace, worst-case aligned dispersion, and bounded-domain trace bounds
from appendix C (`eq:history_kernel_entry_sum`, `eq:history_kernel_trace`,
`eq:geometry_worst`, `eq:geometry_aligned_bound`, `eq:geometry_domain_trace`) for a general
deterministic schedule `β : ℕ → ℝ`.
-/
import EMA.Geometry.Kernel
import EMA.Tracking.PotentialEvolution
import EMA.Tracking.WorstCase

namespace EMA

open Finset

noncomputable section

private lemma sum_symm_eq_diag_add_two_lt (f : ℕ → ℕ → ℝ) (hcomm : ∀ i j, f i j = f j i) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, f i j
      = ∑ t ∈ range T, f t t + 2 * ∑ j ∈ range T, ∑ i ∈ range j, f i j := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hrow : ∑ i ∈ range T, ∑ j ∈ range (T + 1), f i j
        = ∑ i ∈ range T, ∑ j ∈ range T, f i j + ∑ i ∈ range T, f i T := by
      simp_rw [sum_range_succ, sum_add_distrib]
    have hcol : ∑ j ∈ range (T + 1), f T j = ∑ i ∈ range T, f i T + f T T := by
      rw [sum_range_succ]
      congr 1
      exact sum_congr rfl fun i _ => hcomm T i
    rw [sum_range_succ (fun i => ∑ j ∈ range (T + 1), f i j), hrow, hcol, ih]
    rw [sum_range_succ (fun t => f t t), sum_range_succ (fun j => ∑ i ∈ range j, f i j)]
    ring

/-- `eq:history_kernel_trace`: `tr(K_T) = ∑_{t<T} β_{t:T} (1 - β_{t:T})`. -/
theorem kernel_trace (β : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, histKernel β T t t = ∑ t ∈ range T, retProd β t T * (1 - retProd β t T) := by
  simp [histKernel]

/-- `eq:history_kernel_entry_sum`:
`∑_{i,j<T} (K_T)_{ij} = ∑_{t<T} β_{t:T}(1 - β_{t:T}) + 2 ∑_{0≤i<j<T} β_{i:T}(1 - β_{j:T})`. -/
theorem kernel_entry_sum (β : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j
      = ∑ t ∈ range T, retProd β t T * (1 - retProd β t T)
        + 2 * ∑ j ∈ range T, ∑ i ∈ range j, retProd β i T * (1 - retProd β j T) := by
  rw [sum_symm_eq_diag_add_two_lt (histKernel β T) (histKernel_comm β T) T, kernel_trace]
  congr 2
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := (mem_range.mp hi).le
  simp [histKernel, min_eq_left hij, max_eq_right hij]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `eq:geometry_worst` for `2 c_T = tr Σ_T`:
`2 c_T ≤ G² ∑_{t<T} ((1 - β_t) / β_t) β_{t+1:T} (∑_{i≤t} α_i β_{i:t+1})²`
(`β_t ∈ (0, 1)`, `α_t ≥ 0`, `‖u_t‖ ≤ G`). -/
theorem geometry_worst {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {G : ℝ} (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      ≤ G ^ 2 * ∑ t ∈ range T,
          lagWeight β T t * (∑ i ∈ range (t + 1), α i * retProd β i (t + 1)) ^ 2 := by
  have hcp := compression_potential (fun t => (hβ0 t).ne') (online w₀ α u) T
  rw [hcp, mul_sum, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hl := lag_norm_le (fun k => (hβ0 k).le) w₀ hα (t + 1) (fun s _ => hu s)
  have hn := norm_nonneg (lag β (online w₀ α u) (t + 1))
  have hc : 0 ≤ lagWeight β T t := (lagWeight_pos hβ0 hβ1 T t).le
  have hcoef : 2 * ((1 - β t) / (2 * β t) * retProd β (t + 1) T * ‖lag β (online w₀ α u) (t + 1)‖ ^ 2)
      = lagWeight β T t * ‖lag β (online w₀ α u) (t + 1)‖ ^ 2 := by
    unfold lagWeight
    ring
  rw [hcoef]
  calc lagWeight β T t * ‖lag β (online w₀ α u) (t + 1)‖ ^ 2
      ≤ lagWeight β T t * (G * ∑ i ∈ range (t + 1), α i * retProd β i (t + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hl 2) hc
    _ = G ^ 2 * (lagWeight β T t * (∑ i ∈ range (t + 1), α i * retProd β i (t + 1)) ^ 2) := by
        ring

/-- `eq:geometry_aligned_bound` for `2 c_T = tr Σ_T`:
`2 c_T ≤ G² ∑_{i,j<T} α_i α_j (K_T)_{ij}`. -/
theorem geometry_aligned_bound {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {G : ℝ}
    (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      ≤ G ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j := by
  have hw := geometry_worst hβ0 hβ1 w₀ hα u hu T
  refine hw.trans (le_of_eq ?_)
  congr 1
  have hk := (kernel_quadratic (fun t => (hβ0 t).ne') α T).symm
  calc ∑ t ∈ range T, lagWeight β T t * (∑ i ∈ range (t + 1), α i * retProd β i (t + 1)) ^ 2
      = ∑ t ∈ range T, lagWeight β T t * (∑ i ∈ range (t + 1), retProd β i (t + 1) * α i) ^ 2 := by
        refine sum_congr rfl fun t _ => ?_
        congr 2
        exact sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * (α i * α j) := hk
    _ = ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Pairwise form of `2 c_T`: `2 c_T = ½ ∑_{i,j≤T} q_{T,i} q_{T,j} ‖w_i - w_j‖²` (any `β`). -/
theorem two_histMin_pairwise (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) :
    2 * histMin β w T
      = (1 / 2) * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          weight β T i * weight β T j * ‖w i - w j‖ ^ 2 := by
  have hrow : ∀ j, ∑ i ∈ range (T + 1), weight β T i * quadPot (ContinuousLinearMap.id ℝ E) (w i) (w j)
      = histMin β w T + quadPot (ContinuousLinearMap.id ℝ E) (ema β w T) (w j) := by
    intro j
    have h := weighted_quadPot_shift (range (T + 1)) (weight β T) w (weight_sum β T)
      isSymmetric_id (w j)
    rw [← ema_eq_weighted β w T] at h
    rw [h]; rfl
  have hsum : ∑ j ∈ range (T + 1), weight β T j
      * ∑ i ∈ range (T + 1), weight β T i * quadPot (ContinuousLinearMap.id ℝ E) (w i) (w j)
      = 2 * histMin β w T := by
    simp_rw [hrow, mul_add, sum_add_distrib, ← sum_mul, weight_sum, one_mul]
    have : ∑ j ∈ range (T + 1), weight β T j * quadPot (ContinuousLinearMap.id ℝ E) (ema β w T) (w j)
        = histMin β w T := by
      unfold histMin histPot
      refine sum_congr rfl fun j _ => ?_
      rw [quadPot_comm]
    rw [this]; ring
  rw [← hsum, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [quadPot_id, norm_sub_rev]; ring

/-- `eq:geometry_domain_trace` for `2 c_T = tr Σ_T`: if `‖w_i - w_j‖ ≤ D` for `i, j ≤ T` and
`β_t ∈ [0, 1]`, then `2 c_T ≤ (D² / 2) (1 - ∑_{t≤T} q_{T,t}²)`. -/
theorem geometry_domain_trace {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (w : ℕ → E)
    (T : ℕ) {D : ℝ} (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    2 * histMin β w T ≤ (D ^ 2 / 2) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) := by
  rw [two_histMin_pairwise]
  have hq := fun t => weight_nonneg hβ0 hβ1 T t
  have hrow : ∀ i ∈ range (T + 1), ∑ j ∈ range (T + 1), weight β T i * weight β T j * ‖w i - w j‖ ^ 2
      ≤ weight β T i * D ^ 2 - weight β T i ^ 2 * D ^ 2 := by
    intro i hi
    have hiT := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [← add_sum_erase _ _ hi]
    have hz : weight β T i * weight β T i * ‖w i - w i‖ ^ 2 = 0 := by simp
    rw [hz, zero_add]
    have : ∑ j ∈ (range (T + 1)).erase i, weight β T i * weight β T j * ‖w i - w j‖ ^ 2
        ≤ ∑ j ∈ (range (T + 1)).erase i, weight β T i * weight β T j * D ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      have hjT := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hj))
      have h0 := norm_nonneg (w i - w j)
      have h1 := hD i hiT j hjT
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (mul_nonneg (hq i) (hq j))
    have hfull : ∑ j ∈ (range (T + 1)).erase i, weight β T i * weight β T j * D ^ 2
        = weight β T i * D ^ 2 - weight β T i ^ 2 * D ^ 2 := by
      have h1 := add_sum_erase (range (T + 1)) (fun j => weight β T i * weight β T j * D ^ 2) hi
      have h2 : ∑ j ∈ range (T + 1), weight β T i * weight β T j * D ^ 2 = weight β T i * D ^ 2 := by
        rw [← sum_mul, ← mul_sum, weight_sum, mul_one]
      linear_combination h1 + h2
    rw [← hfull]
    exact this
  have hS := sum_le_sum hrow
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, weight_sum, one_mul] at hS
  linarith

end

end EMA
