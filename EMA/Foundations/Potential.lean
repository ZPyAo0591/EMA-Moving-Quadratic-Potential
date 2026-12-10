/-
Moving quadratic potentials (appendix A, `eq:moving_potential`, and the historical potential
`Q_T` defined after `prop:moving_quadratic_potential`).

* `quadPot H c z = ½ ⟪z - c, H (z - c)⟫` (a quadratic centred at `c`).
* `phi H w t z = φ_t(z; H) = quadPot H (w (t+1)) z` for `t ≥ 0`.
  The paper also uses `φ_{-1}(z; H)`, whose centre is `w_0`; we avoid the integer index by
  writing `quadPot H (w t) z` for `φ_{t-1}(z; H)` with `t ≥ 0`.
* `histPot β H w T z = Q_T(z; H) = ∑_{t=0}^T q_{T,t} φ_{t-1}(z; H)`.
* `histMin β w T = c_T = Q_T(w̃_T)` with `H = I`.

The paper's "symmetric `H ∈ ℝ^{d×d}`" is modelled by a continuous linear operator
`H : E →L[ℝ] E` on a real inner product space, with `IsSelfAdjoint H` assumed in the
theorems that need it. `H = I` is `ContinuousLinearMap.id ℝ E`.
-/
import EMA.Foundations.Dynamics

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic potential `½ (z - c)ᵀ H (z - c)`. -/
def quadPot (H : E →L[ℝ] E) (c z : E) : ℝ := (1 / 2) * inner ℝ (z - c) (H (z - c))

/-- `φ_t(z; H)`: quadratic potential centred at the next online iterate `w_{t+1}`. -/
def phi (H : E →L[ℝ] E) (w : ℕ → E) (t : ℕ) (z : E) : ℝ := quadPot H (w (t + 1)) z

/-- Historical potential `Q_T(z; H) = ∑_{t=0}^T q_{T,t} φ_{t-1}(z; H)`. -/
def histPot (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (T : ℕ) (z : E) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * quadPot H (w t) z

/-- `c_T = Q_T(w̃_T)` (identity curvature). -/
def histMin (β : ℝ) (w : ℕ → E) (T : ℕ) : ℝ :=
  histPot β (ContinuousLinearMap.id ℝ E) w T (ema β w T)

lemma quadPot_id (c z : E) :
    quadPot (ContinuousLinearMap.id ℝ E) c z = (1 / 2) * ‖z - c‖ ^ 2 := by
  simp [quadPot]

end

end EMA
