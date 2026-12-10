/-
Optimizer update maps used in `prop:optimizer_updates` (appendix A).

Indices are shifted so that the paper's `m_{-1} = v_{-1} = 0` initialisation becomes the
`t = 0` clause: `m_0 = (1-β₁) g_0`, `m_{t+1} = β₁ m_t + (1-β₁) g_{t+1}`.
Coordinatewise operations (Adam, signSGD) are stated for vectors `ι → ℝ` with `ι` a finite
coordinate type; the Euclidean norm used in the paper is obtained through
`EuclideanSpace ℝ ι` (= `PiLp 2`) when bounds are stated.

The idealised Muon polar update `pol(X) = P Rᵀ` is defined in `EMA/Foundations/Polar.lean`
as `X (XᵀX)^{+1/2}` and identified with `P Rᵀ` for every compact SVD (`EMA.pol_of_svd`).
-/
import EMA.Foundations.Weights

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First moment `m_t = β₁ m_{t-1} + (1-β₁) g_t` with `m_{-1} = 0`. -/
def momentum (β₁ : ℝ) (g : ℕ → E) : ℕ → E
  | 0 => (1 - β₁) • g 0
  | t + 1 => β₁ • momentum β₁ g t + (1 - β₁) • g (t + 1)

variable {ι : Type*}

/-- Second moment `v_t = β₂ v_{t-1} + (1-β₂) g_t^{⊙2}` with `v_{-1} = 0` (coordinatewise). -/
def secondMoment (β₂ : ℝ) (g : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun j => (1 - β₂) * g 0 j ^ 2
  | t + 1 => fun j => β₂ * secondMoment β₂ g t j + (1 - β₂) * g (t + 1) j ^ 2

/-- Normalised moment weights `a_{t,s} = (1-β₁) β₁^{t-s} / (1-β₁^{t+1})` (with `0^0 = 1`,
which is Lean's convention for `pow`). The same formula with `β₂` gives `b_{t,s}`. -/
def momentWeight (β : ℝ) (t s : ℕ) : ℝ := (1 - β) * β ^ (t - s) / (1 - β ^ (t + 1))

/-- Bias-corrected Adam direction `u_t = m̂_t / (√v̂_t + ε)` (coordinatewise). -/
def adamUpdate (β₁ β₂ ε : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ := fun j =>
  (momentum β₁ g t j / (1 - β₁ ^ (t + 1))) /
    (Real.sqrt (secondMoment β₂ g t j / (1 - β₂ ^ (t + 1))) + ε)

/-- signSGD direction, coordinatewise `sign`, with `sign 0 = 0`. -/
def signUpdate (g : ι → ℝ) : ι → ℝ := fun j => Real.sign (g j)

end

end EMA
