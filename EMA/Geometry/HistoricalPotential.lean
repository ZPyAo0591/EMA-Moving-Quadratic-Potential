/-
Historical quadratic potential `Q_T(z; H) = ∑_{t=0}^T q_{T,t} φ_{t-1}(z; H)` for a general
deterministic schedule `β : ℕ → ℝ` (appendix A and Proposition B.2).
-/
import EMA.Auxiliary.Quadratic
import EMA.Tracking.Expansion
import EMA.Tracking.Variational

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Q_{T+1}(z; H) = β_T Q_T(z; H) + (1 - β_T) φ_T(z; H)`. -/
theorem histPot_succ (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w (T + 1) z = β T * histPot β H w T z + (1 - β T) * phi H w T z := by
  unfold histPot phi
  rw [sum_range_succ (n := T + 1), weight_succ_self, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht)), mul_assoc]

/-- Value form of `eq:quadratic_identity`:
`Q_T(z; H) = Q_T(w̃_T; H) + ½ (z - w̃_T)ᵀ H (z - w̃_T)`. -/
theorem histPot_eq_min_add (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w T z = histPot β H w T (ema β w T) + quadPot H (ema β w T) z := by
  unfold histPot
  rw [ema_eq_weighted]
  exact weighted_quadPot_shift _ _ _ (weight_sum β T) hH z

/-- Historical-potential recursion supporting Proposition B.2. -/
theorem historical_recursion (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w (T + 1) z
        = β T * histPot β H w T (ema β w T) + β T * quadPot H (ema β w T) z
          + (1 - β T) * phi H w T z ∧
    histPot β H w (T + 1) z
        = β T * histPot β H w T (ema β w T) + β T * (1 - β T) * phi H w T (ema β w T)
          + quadPot H (ema β w (T + 1)) z := by
  have h1 : histPot β H w (T + 1) z
      = β T * histPot β H w T (ema β w T) + β T * quadPot H (ema β w T) z
        + (1 - β T) * phi H w T z := by
    rw [histPot_succ, histPot_eq_min_add β hH w T z]; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold phi quadPot
  set a := z - ema β w T
  set b := z - w (T + 1)
  have hd : ema β w T - w (T + 1) = b - a := by simp only [a, b]; abel
  have he : z - ema β w (T + 1) = β T • a + (1 - β T) • b := by
    simp only [a, b]; rw [ema_succ]; module
  rw [hd, he]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hs : inner ℝ b (H a) = inner ℝ a (H b) := by
    have := hH b a
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, real_inner_comm]
  rw [hs]
  ring

/-- `eq:Qmin_recursion`: `Q_{T+1}(w̃_{T+1}; H) = β_T Q_T(w̃_T; H) + β_T (1 - β_T) φ_T(w̃_T; H)`. -/
theorem Qmin_recursion (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) :
    histPot β H w (T + 1) (ema β w (T + 1))
      = β T * histPot β H w T (ema β w T) + β T * (1 - β T) * phi H w T (ema β w T) := by
  rw [(historical_recursion β hH w T _).2, quadPot_self, add_zero]

/-- Equivalent `Qmin` recursion expressed via `φ_T(w̃_{T+1}; H)` for `β_T ≠ 0`. -/
theorem Qmin_recursion_lag {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w : ℕ → E) (T : ℕ) :
    histPot β H w (T + 1) (ema β w (T + 1))
      = β T * histPot β H w T (ema β w T)
        + ((1 - β T) / β T) * phi H w T (ema β w (T + 1)) := by
  rw [Qmin_recursion β hH, fixed_center_contraction β H w T]
  field_simp [hβ T]

/-- Scalar compression potential recursion for `c_T = Q_T(w̃_T)`. -/
theorem histMin_recursion {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) (w : ℕ → E) (T : ℕ) :
    histMin β w (T + 1)
      = β T * histMin β w T + ((1 - β T) / (2 * β T)) * ‖lag β w (T + 1)‖ ^ 2 := by
  have h := Qmin_recursion_lag hβ (H := ContinuousLinearMap.id ℝ E) isSymmetric_id w T
  unfold histMin
  rw [h]
  simp only [phi, quadPot_id, lag]
  ring

lemma histPot_zero_ema (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E) :
    histPot β H w 0 (ema β w 0) = 0 := by
  simp [histPot, quadPot_self]

/-- Closed form `Q_T(w̃_T; H) = ∑_{t=0}^{T-1} (1 - β_t) β_{t:T} φ_t(w̃_t; H)`. -/
theorem histPot_ema_closed_form (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) :
    histPot β H w T (ema β w T)
      = ∑ t ∈ range T, (1 - β t) * retProd β t T * phi H w t (ema β w t) := by
  induction T with
  | zero => simpa using histPot_zero_ema β H w
  | succ T ih =>
    rw [Qmin_recursion β hH, ih, sum_range_succ, retProd_step, mul_sum]
    have hsum : ∑ t ∈ range T, β T * ((1 - β t) * retProd β t T * phi H w t (ema β w t))
        = ∑ t ∈ range T, (1 - β t) * retProd β t (T + 1) * phi H w t (ema β w t) := by
      refine sum_congr rfl fun t ht => ?_
      rw [retProd_succ_right β (Nat.le_of_lt (mem_range.mp ht))]
      ring
    rw [hsum]
    ring

/-- `Q_T(w_T; H) - Q_T(w̃_T; H) = φ_{T-1}(w̃_T; H)` (symmetric `H`). -/
theorem histPot_online_sub_ema (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) :
    histPot β H w T (w T) - histPot β H w T (ema β w T) = quadPot H (w T) (ema β w T) := by
  rw [histPot_eq_min_add β hH w T (w T), quadPot_comm]; ring

end

end EMA
