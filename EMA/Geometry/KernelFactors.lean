/-
Closed forms and scalar trace bounds from the proof of `thm:geometry_energy` and the text before
`thm:explicit_history` (appendix C). These are material claims, not counted as results. They are
deterministic prerequisites of the phase-4 theorem `thm:explicit_history`.

* `geom_sum_shift`        : `(1-β) ∑_{i<s} β^{s-i} = β(1-β^s)`.
* `dispersion_profile`    : `(1-β) ∑_{s=1}^T β^{T-s}(1-β^s)² = (1-β^T)(1+β^{T+1}) - 2T(1-β)β^T`.
* `kernel_sum`, `kernel_trace` : `eq:history_geometric_factors` (multiplied-out and divided forms).
* `constant_tracking_le`  : `(1-β^T)(1+β^{T+1}) - 2T(1-β)β^T ≤ (1-β^T)³` (`β ∈ [0,1]`), i.e. the
  last inequality of `eq:geometry_constant_tracking_bound` (issue 11 of `mathematical_issues.md`).
* `geometry_worst`, `geometry_constant_exact_bound` : `eq:geometry_worst`,
  `eq:geometry_constant_exact_bound` and `eq:geometry_constant_tracking_bound`, stated for
  `tr Σ_T = 2c_T` (we use `2 c_T`, which needs no finite dimension; `trace_histCov` identifies them).
* `weight_sq_sum`, `geometry_domain_trace` : `1 - ∑q² = 2β(1-β^{2T})/(1+β)` and
  `eq:geometry_domain_trace`.
-/
import EMA.Geometry.Kernel
import EMA.Tracking.PotentialEvolution
import EMA.Tracking.WorstCase

namespace EMA

open Finset

noncomputable section

lemma geom_sum_shift (β : ℝ) (s : ℕ) :
    (1 - β) * ∑ i ∈ range s, β ^ (s - i) = β * (1 - β ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : ∑ i ∈ range (s + 1), β ^ (s + 1 - i) = β * ∑ i ∈ range s, β ^ (s - i) + β := by
      rw [sum_range_succ, Nat.add_sub_cancel_left, pow_one, mul_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [show s + 1 - i = (s - i) + 1 by have := mem_range.mp hi; omega, pow_succ, mul_comm]
    rw [h, mul_add, mul_left_comm, ih, pow_succ]; ring

/-- `(1-β) ∑_{s=1}^T β^{T-s}(1-β^s)² = (1-β^T)(1+β^{T+1}) - 2T(1-β)β^T`. -/
theorem dispersion_profile (β : ℝ) (T : ℕ) :
    (1 - β) * ∑ s ∈ Icc 1 T, β ^ (T - s) * (1 - β ^ s) ^ 2
      = (1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∑ s ∈ Icc 1 (T + 1), β ^ (T + 1 - s) * (1 - β ^ s) ^ 2
        = β * ∑ s ∈ Icc 1 T, β ^ (T - s) * (1 - β ^ s) ^ 2 + (1 - β ^ (T + 1)) ^ 2 := by
      rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [show T + 1 - s = (T - s) + 1 by have := (mem_Icc.mp hs).2; omega, pow_succ]; ring
    rw [h, mul_add, mul_left_comm, ih]
    push_cast
    ring

/-- `eq:history_geometric_factors`, first line, multiplied out:
`(1-β)² ∑_{i,j<T} (K_T)_{ij} = β((1-β^T)(1+β^{T+1}) - 2T(1-β)β^T)` (`β ≠ 0`). -/
theorem kernel_sum {β : ℝ} (hβ : β ≠ 0) (T : ℕ) :
    (1 - β) ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j
      = β * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) := by
  have h := kernel_quadratic hβ (fun _ => (1 : ℝ)) T
  simp only [mul_one] at h
  rw [h, ← dispersion_profile, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hg := geom_sum_shift β s
  have : (1 - β) ^ 2 * ((1 - β) / β * (β ^ (T - s) * (∑ i ∈ range s, β ^ (s - i)) ^ 2))
      = (1 - β) / β * β ^ (T - s) * ((1 - β) * ∑ i ∈ range s, β ^ (s - i)) ^ 2 := by ring
  rw [this, hg]
  field_simp

/-- `eq:history_geometric_factors`, first line (`β ∉ {0,1}`). -/
theorem kernel_sum_eq {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j
      = β / (1 - β) ^ 2 * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) := by
  have h := kernel_sum hβ0 T
  have h1 : (1 - β) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hβ1))
  field_simp
  linarith

/-- `eq:history_geometric_factors`, second line, multiplied out:
`(1-β²) tr K_T = β(1-β^T)(1-β^{T+1})` (any `β`). -/
theorem kernel_trace (β : ℝ) (T : ℕ) :
    (1 - β ^ 2) * ∑ t ∈ range T, histKernel β T t t = β * (1 - β ^ T) * (1 - β ^ (T + 1)) := by
  simp only [histKernel, min_self, max_self]
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∑ t ∈ range (T + 1), β ^ (T + 1 - t) * (1 - β ^ (T + 1 - t))
        = ∑ t ∈ range T, β ^ (T + 1 - t) * (1 - β ^ (T + 1 - t)) + β * (1 - β) := by
      rw [sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    -- reindex: `∑_{t<T} f(T+1-t) = ∑_{t<T} f(T-t) evaluated one step later`
    have hr : ∀ n : ℕ, ∑ t ∈ range n, β ^ (n - t) * (1 - β ^ (n - t))
        = ∑ k ∈ range n, β ^ (k + 1) * (1 - β ^ (k + 1)) := by
      intro n
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      rw [show n - (n - 1 - k) = k + 1 by have := mem_range.mp hk; omega]
    rw [hr] at ih ⊢
    rw [sum_range_succ, mul_add, ih]
    ring

/-- `eq:history_geometric_factors`, second line (`β² ≠ 1`). -/
theorem kernel_trace_eq {β : ℝ} (hβ : β ^ 2 ≠ 1) (T : ℕ) :
    ∑ t ∈ range T, histKernel β T t t = β * (1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) := by
  have h := kernel_trace β T
  have h1 : 1 - β ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [eq_div_iff h1, ← h]; ring

/-- Last inequality of `eq:geometry_constant_tracking_bound` (issue 11):
`(1-β^T)(1+β^{T+1}) - 2T(1-β)β^T ≤ (1-β^T)³` for `0 ≤ β ≤ 1`. -/
theorem constant_tracking_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (T : ℕ) :
    (1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T ≤ (1 - β ^ T) ^ 3 := by
  rw [← dispersion_profile]
  -- `(1-β^T)³ = (1-β) ∑_{s=1}^T β^{T-s} (1-β^T)²`
  have hg : (1 - β) * ∑ s ∈ Icc 1 T, β ^ (T - s) = 1 - β ^ T := by
    rw [sum_Icc_one_eq_sum_range]
    have := geom_sum_shift β T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_add, mul_one]
      have e : ∑ x ∈ range T, β ^ (T + 1 - (x + 1)) = ∑ x ∈ range T, β ^ (T - (x + 1)) * β := by
        refine sum_congr rfl fun x hx => ?_
        rw [← pow_succ, show T - (x + 1) + 1 = T + 1 - (x + 1) by
          have := mem_range.mp hx; omega]
      rw [e, ← sum_mul, ← mul_assoc, ih (geom_sum_shift β T), pow_succ]; ring
  have hT : 0 ≤ 1 - β ^ T := sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1)
  calc (1 - β) * ∑ s ∈ Icc 1 T, β ^ (T - s) * (1 - β ^ s) ^ 2
      ≤ (1 - β) * ∑ s ∈ Icc 1 T, β ^ (T - s) * (1 - β ^ T) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => ?_) (by linarith)
        obtain ⟨h1, h2⟩ := mem_Icc.mp hs
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 _)
        have hs0 : 0 ≤ 1 - β ^ s := sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1)
        have : β ^ T ≤ β ^ s := pow_le_pow_of_le_one hβ0 hβ1 h2
        nlinarith
    _ = (1 - β ^ T) ^ 3 := by
        rw [← sum_mul, ← mul_assoc, hg]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `eq:geometry_worst` for `2c_T = tr Σ_T`:
`2c_T ≤ (1-β)G²/β ∑_{t=1}^T β^{T-t} (∑_{i<t} α_i β^{t-i})²` (`β ∈ (0,1)`, `α_t ≥ 0`,
`‖u_t‖ ≤ G`). -/
theorem geometry_worst {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {G : ℝ} (w₀ : E) {α : ℕ → ℝ}
    (hα : ∀ t, 0 ≤ α t) (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) (T : ℕ) :
    2 * histMin β (online w₀ α u) T
      ≤ (1 - β) * G ^ 2 / β * ∑ t ∈ Icc 1 T,
          β ^ (T - t) * (∑ i ∈ range t, α i * β ^ (t - i)) ^ 2 := by
  have hcp := compression_potential hβ0.ne' (online w₀ α u) T
  rw [← sum_Icc_one_eq_sum_range (M := ℝ)
    (fun t => β ^ (T - t) * ‖lag β (online w₀ α u) t‖ ^ 2) T] at hcp
  rw [hcp, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hl := lag_norm_le hβ0.le w₀ hα u t (fun s _ => hu s)
  have hn := norm_nonneg (lag β (online w₀ α u) t)
  have hc : 0 ≤ (1 - β) / β * β ^ (T - t) := by
    have : 0 ≤ 1 - β := by linarith
    positivity
  calc 2 * ((1 - β) / (2 * β) * (β ^ (T - t) * ‖lag β (online w₀ α u) t‖ ^ 2))
      = (1 - β) / β * β ^ (T - t) * ‖lag β (online w₀ α u) t‖ ^ 2 := by
        field_simp
    _ ≤ (1 - β) / β * β ^ (T - t) * (G * ∑ i ∈ range t, α i * β ^ (t - i)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hl 2) hc
    _ = _ := by ring

/-- Constant step: `eq:geometry_constant_exact_bound` and `eq:geometry_constant_tracking_bound`,
`2c_T ≤ α²βG²/(1-β)² ((1-β^T)(1+β^{T+1}) - 2T(1-β)β^T) ≤ α²βG²(1-β^T)³/(1-β)²`. -/
theorem geometry_constant_exact_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {G α : ℝ} (w₀ : E)
    (hα : 0 ≤ α) (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) (T : ℕ) :
    2 * histMin β (online w₀ (fun _ => α) u) T
        ≤ α ^ 2 * β * G ^ 2 / (1 - β) ^ 2
          * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) ∧
      α ^ 2 * β * G ^ 2 / (1 - β) ^ 2
          * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
        ≤ α ^ 2 * β * G ^ 2 * (1 - β ^ T) ^ 3 / (1 - β) ^ 2 := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hw := geometry_worst hβ0 hβ1 w₀ (fun _ => hα) u hu T
  constructor
  · refine hw.trans (le_of_eq ?_)
    have hs : ∀ s : ℕ, (∑ i ∈ range s, α * β ^ (s - i)) = α * β * (1 - β ^ s) / (1 - β) := by
      intro s
      rw [← mul_sum, eq_div_iff h1β, mul_assoc, mul_comm (∑ i ∈ range s, β ^ (s - i)),
        geom_sum_shift]; ring
    have hterm : ∀ s : ℕ, β ^ (T - s) * (∑ i ∈ range s, α * β ^ (s - i)) ^ 2
        = (α * β / (1 - β)) ^ 2 * (β ^ (T - s) * (1 - β ^ s) ^ 2) := by
      intro s; rw [hs]; ring
    rw [sum_congr rfl fun s _ => hterm s, ← mul_sum, ← dispersion_profile]
    field_simp
  · have hc := constant_tracking_le hβ0.le hβ1.le T
    have hk : 0 ≤ α ^ 2 * β * G ^ 2 / (1 - β) ^ 2 := by positivity
    calc _ ≤ α ^ 2 * β * G ^ 2 / (1 - β) ^ 2 * (1 - β ^ T) ^ 3 :=
          mul_le_mul_of_nonneg_left hc hk
      _ = _ := by ring

/-- `(1+β)(1 - ∑_{t≤T} q_{T,t}²) = 2β(1-β^{2T})` (any `β`). -/
theorem weight_sq_sum (β : ℝ) (T : ℕ) :
    (1 + β) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) = 2 * β * (1 - β ^ (2 * T)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∑ t ∈ range (T + 1 + 1), weight β (T + 1) t ^ 2
        = β ^ 2 * ∑ t ∈ range (T + 1), weight β T t ^ 2 + (1 - β) ^ 2 := by
      rw [sum_range_succ, weight_succ_self, mul_sum]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))]; ring
    rw [h]
    linear_combination β ^ 2 * ih

/-- Pairwise form of `2c_T`: `2c_T = ½ ∑_{i,j≤T} q_i q_j ‖w_i - w_j‖²` (any `β`). -/
theorem two_histMin_pairwise (β : ℝ) (w : ℕ → E) (T : ℕ) :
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

/-- `eq:geometry_domain_trace` for `2c_T = tr Σ_T`: if `‖w_i - w_j‖ ≤ D` for `i, j ≤ T` and
`0 ≤ β ≤ 1`, then `2c_T ≤ βD²(1-β^{2T})/(1+β)`. -/
theorem geometry_domain_trace {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ) {D : ℝ}
    (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    2 * histMin β w T ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β) := by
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
  have hw := weight_sq_sum β T
  have h1b : 0 < 1 + β := by linarith
  rw [le_div_iff₀ h1b]
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  nlinarith

end

end EMA
