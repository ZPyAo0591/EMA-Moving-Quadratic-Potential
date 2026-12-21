/-
Historical quadratic potential `Q_T(z; H) = ∑_{t=0}^T q_{T,t} φ_{t-1}(z; H)` (appendix A, and the
scalar identities in Proposition B.2).

* `histPot_succ`            : `Q_{T+1}(z;H) = β Q_T(z;H) + (1-β) φ_T(z;H)` (any `β`, any `H`).
* `histPot_eq_min_add`      : value form of `eq:quadratic_identity`,
  `Q_T(z;H) = Q_T(w̃_T;H) + ½ (z - w̃_T)ᵀ H (z - w̃_T)` (symmetric `H`).
* `historical_recursion`    : the historical-potential recursion supporting B.2 (both lines).
* `Qmin_recursion`          : `eq:Qmin_recursion`.
* `histPot_ema_closed_form` : `Q_T(w̃_T;H) = (1-β) ∑_{t<T} β^{T-t} φ_t(w̃_t;H)`.
* `histPot_online_sub_ema`  : `Q_T(w_T;H) - Q_T(w̃_T;H) = φ_{T-1}(w̃_T;H)`.

See `histPot_ema_eq_trace` in `EMA.Geometry.HistoricalCovariance` for the trace identity.
-/
import EMA.Auxiliary.Quadratic
import EMA.Tracking.Expansion

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Q_{T+1}(z;H) = β Q_T(z;H) + (1-β) φ_T(z;H)`. -/
theorem histPot_succ (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w (T + 1) z = β * histPot β H w T z + (1 - β) * phi H w T z := by
  unfold histPot phi
  rw [sum_range_succ (n := T + 1), weight_succ_self, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht)), mul_assoc]

/-- Value form of `eq:quadratic_identity`: `Q_T(z;H) = Q_T(w̃_T;H) + ½(z - w̃_T)ᵀH(z - w̃_T)`. -/
theorem histPot_eq_min_add (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w T z = histPot β H w T (ema β w T) + quadPot H (ema β w T) z := by
  unfold histPot
  rw [ema_eq_weighted]
  exact weighted_quadPot_shift _ _ _ (weight_sum β T) hH z

/-- the historical-potential recursion supporting B.2 (second and third lines). -/
theorem historical_recursion (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w (T + 1) z
        = β * histPot β H w T (ema β w T) + β * quadPot H (ema β w T) z
          + (1 - β) * phi H w T z ∧
    histPot β H w (T + 1) z
        = β * histPot β H w T (ema β w T) + β * (1 - β) * phi H w T (ema β w T)
          + quadPot H (ema β w (T + 1)) z := by
  have h1 : histPot β H w (T + 1) z
      = β * histPot β H w T (ema β w T) + β * quadPot H (ema β w T) z
        + (1 - β) * phi H w T z := by
    rw [histPot_succ, histPot_eq_min_add β hH w T z]; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  -- complete the square: β q(z - w̃_T) + (1-β) q(z - w_{T+1})
  --   = β(1-β) q(w̃_T - w_{T+1}) + q(z - w̃_{T+1})
  unfold phi quadPot
  set a := z - ema β w T
  set b := z - w (T + 1)
  have hd : ema β w T - w (T + 1) = b - a := by simp only [a, b]; abel
  have he : z - ema β w (T + 1) = β • a + (1 - β) • b := by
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

/-- `eq:Qmin_recursion`: `Q_{T+1}(w̃_{T+1};H) = β Q_T(w̃_T;H) + β(1-β) φ_T(w̃_T;H)`. -/
theorem Qmin_recursion (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) :
    histPot β H w (T + 1) (ema β w (T + 1))
      = β * histPot β H w T (ema β w T) + β * (1 - β) * phi H w T (ema β w T) := by
  rw [(historical_recursion β hH w T _).2, quadPot_self, add_zero]

lemma histPot_zero_ema (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) :
    histPot β H w 0 (ema β w 0) = 0 := by
  simp [histPot, quadPot_self]

/-- Closed form `Q_T(w̃_T;H) = (1-β) ∑_{t=0}^{T-1} β^{T-t} φ_t(w̃_t;H)`. -/
theorem histPot_ema_closed_form (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) :
    histPot β H w T (ema β w T)
      = (1 - β) * ∑ t ∈ range T, β ^ (T - t) * phi H w t (ema β w t) := by
  induction T with
  | zero => simpa using histPot_zero_ema β H w
  | succ T ih =>
    have h1 : T + 1 - T = 1 := by omega
    rw [Qmin_recursion β hH, ih, sum_range_succ, h1, pow_one, mul_add, mul_sum, mul_sum,
      mul_sum]
    have : ∀ t ∈ range T, β * ((1 - β) * (β ^ (T - t) * phi H w t (ema β w t)))
        = (1 - β) * (β ^ (T + 1 - t) * phi H w t (ema β w t)) := by
      intro t ht
      rw [show T + 1 - t = (T - t) + 1 by have := mem_range.mp ht; omega, pow_succ]; ring
    rw [sum_congr rfl this]
    ring

/-- `Q_T(w_T;H) - Q_T(w̃_T;H) = φ_{T-1}(w̃_T;H)` (symmetric `H`). -/
theorem histPot_online_sub_ema (β : ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (T : ℕ) :
    histPot β H w T (w T) - histPot β H w T (ema β w T) = quadPot H (w T) (ema β w T) := by
  rw [histPot_eq_min_add β hH w T (w T), quadPot_comm]; ring

end

end EMA
