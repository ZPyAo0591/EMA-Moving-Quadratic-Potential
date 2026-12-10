/-
Statistical and temporal-response definitions (appendices A, D, E).

* `empRisk ℓ Z w = 𝓛_S(w) = N⁻¹ ∑_{i} ℓ(w; Z_i)` for a dataset `Z : Fin N → 𝒵`.
* `popRisk P ℓ w = 𝓛_P(w) = ∫ ℓ(w; z) dP(z)` (Bochner integral; equals `0` if not integrable,
  so theorems must carry integrability hypotheses explicitly).
* `objLag β 𝓛 w T = p_T = ∑_{t<T} β^{T-t} (𝓛(w_t) - 𝓛(w_{t+1}))` (`eq:objective_lag`).
* `responseKernel β r k = h_k = (1-β) ∑_{j=0}^k β^{k-j} r^j` (`eq:response_kernel`).
* `rhoT β r T = ρ_T(r) = ∑_{t=0}^T q_{T,t} r^t` (with `r^0 = 1`, Lean's convention).
* `chiT β r T = χ_T(β,r) = (1-β)² ∑_{s,t<T} β^{s+t} r^{|s-t|}` (`eq:finite_memory_variance`).
* `chiStar β r T = χ*_T(β,r) = ∑_{i,j≤T} q_{T,i} q_{T,j} r^{|i-j|}` (`thm:correlated_predictive_benefit`).
-/
import EMA.Foundations.Weights

namespace EMA

open Finset MeasureTheory

noncomputable section

variable {W 𝒵 : Type*}

/-- Empirical risk on a dataset of size `N`. -/
def empRisk {N : ℕ} (ℓ : W → 𝒵 → ℝ) (Z : Fin N → 𝒵) (w : W) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ℓ w (Z i)

/-- Population risk. -/
def popRisk [MeasurableSpace 𝒵] (P : Measure 𝒵) (ℓ : W → 𝒵 → ℝ) (w : W) : ℝ :=
  ∫ z, ℓ w z ∂P

/-- Discounted objective progress `p_T`. -/
def objLag (β : ℝ) (L : W → ℝ) (w : ℕ → W) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, β ^ (T - t) * (L (w t) - L (w (t + 1)))

/-- Retained impulse response `h_k`. -/
def responseKernel (β r : ℝ) (k : ℕ) : ℝ :=
  (1 - β) * ∑ j ∈ range (k + 1), β ^ (k - j) * r ^ j

/-- `ρ_T(r)`. -/
def rhoT (β r : ℝ) (T : ℕ) : ℝ := ∑ t ∈ range (T + 1), weight β T t * r ^ t

/-- Finite temporal correlation kernel `χ_T(β, r)`. -/
def chiT (β r : ℝ) (T : ℕ) : ℝ :=
  (1 - β) ^ 2 * ∑ s ∈ range T, ∑ t ∈ range T, β ^ (s + t) * r ^ (Int.natAbs ((s : ℤ) - t))

/-- `χ*_T(β, r)`. -/
def chiStar (β r : ℝ) (T : ℕ) : ℝ :=
  ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
    weight β T i * weight β T j * r ^ (Int.natAbs ((i : ℤ) - j))

end

end EMA
