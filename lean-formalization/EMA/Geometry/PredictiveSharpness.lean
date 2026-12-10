/-
Coefficient form of the sharpness claims of `thm:predictive_memory`.

"The coefficient of `M(x)c_T` is sharp, even for scalar predictions": if a constant `C` makes
`‖f(w̃_T) - f̄_T‖ ≤ C · M c_T` true for *every* scalar model whose Jacobian is `M`-Lipschitz on the
hull of the history, and the history has `c_T > 0`, then `C ≥ 1`.
"The inequality is sharp when the `M_t(x)` are equal": the same for the local bound
`(1-β) ∑_{t<T} β^{T-t} M φ_t(w̃_t)` with all `M_t = M`.

Both follow from the equality cases `EMA.predictive_memory_sharp` and
`EMA.predictive_memory_local_sharp` (model `f(w) = M‖w‖²/2`).
-/
import EMA.Geometry.PredictiveMemory

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Optimality of the coefficient in `eq:predictive_memory` (scalar predictions). -/
theorem predictive_memory_coeff_optimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E)
    (T : ℕ) {M : ℝ} (hM : 0 < M) (hc : 0 < histMin β w T) (C : ℝ)
    (hC : ∀ (f : E → ℝ) (J : E → E →L[ℝ] ℝ),
      (∀ z ∈ convexHull ℝ (histSet w T),
        HasFDerivWithinAt f (J z) (convexHull ℝ (histSet w T)) z) →
      (∀ a ∈ convexHull ℝ (histSet w T), ∀ b ∈ convexHull ℝ (histSet w T),
        ‖J a - J b‖ ≤ M * ‖a - b‖) →
      ‖f (ema β w T) - predAvg β f w T‖ ≤ C * (M * histMin β w T)) :
    1 ≤ C := by
  obtain ⟨hd, hJ, -, heq⟩ := predictive_memory_sharp hβ0 hβ1 w T hM.le
  have h := hC (sqModel M) (sqModelJac M) (fun z _ => (hd z).hasFDerivWithinAt)
    (fun a _ b _ => hJ a b)
  rw [heq] at h
  have hpos : 0 < M * histMin β w T := mul_pos hM hc
  nlinarith

/-- Optimality of `eq:local_prediction_error` when all `M_t` equal `M` (scalar predictions). -/
theorem predictive_memory_local_coeff_optimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (w : ℕ → E) (T : ℕ) {M : ℝ} (hM : 0 < M) (hc : 0 < histMin β w T) (C : ℝ)
    (hC : ∀ (f : E → ℝ) (J : E → E →L[ℝ] ℝ),
      (∀ t < T, ∀ z ∈ segment ℝ (ema β w t) (w (t + 1)),
        HasFDerivWithinAt f (J z) (segment ℝ (ema β w t) (w (t + 1))) z) →
      (∀ t < T, ∀ a ∈ segment ℝ (ema β w t) (w (t + 1)),
        ∀ b ∈ segment ℝ (ema β w t) (w (t + 1)), ‖J a - J b‖ ≤ M * ‖a - b‖) →
      ‖predAvg β f w T - f (ema β w T)‖
        ≤ C * ((1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t))) :
    1 ≤ C := by
  obtain ⟨hd, hJ, -, -⟩ := predictive_memory_sharp hβ0 hβ1 w T hM.le
  have h := hC (sqModel M) (sqModelJac M) (fun _ _ z _ => (hd z).hasFDerivWithinAt)
    (fun _ _ a _ b _ => hJ a b)
  rw [predictive_memory_local_sharp hβ0 hβ1 w T hM.le] at h
  have hS : (1 - β) * ∑ t ∈ range T,
      β ^ (T - t) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t) = M * histMin β w T := by
    rw [histMin_closed_form, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [hS] at h
  have hpos : 0 < M * histMin β w T := mul_pos hM hc
  nlinarith

end

end EMA
