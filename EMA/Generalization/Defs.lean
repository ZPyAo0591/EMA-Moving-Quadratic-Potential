/-
Statistical and temporal-response definitions for general schedules `β : ℕ → ℝ`
(appendices A, D, E).

* `empRisk ℓ Z w = 𝓛_S(w) = N⁻¹ ∑_{i} ℓ(w; Z_i)` for a dataset `Z : Fin N → 𝒵`.
* `popRisk P ℓ w = 𝓛_P(w) = ∫ ℓ(w; z) dP(z)`.
* `objLag β 𝓛 w T = p_T = ∑_{t<T} β_{t:T} (𝓛(w_t) - 𝓛(w_{t+1}))` (`eq:objective_lag`).
* `responseKernel β r T s = H_{T,s}(r) = ∑_{t=s+1}^T q_{T,t} r^{t-1-s}` (`eq:response_kernel`).
* `rhoT β r T = ρ_T(r) = ∑_{t=0}^T q_{T,t} r^t` (with `r^0 = 1`, Lean's convention).
* `chiT β r T = χ_T(r) = ∑_{s,t=1}^T q_{T,s} q_{T,t} r^{|s-t|}` (`eq:memory_variance`).
* `chiStar β r T = χ*_T(r) = ∑_{s,t=0}^T q_{T,s} q_{T,t} r^{|s-t|}` (`eq:memory_variance`).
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

/-- Discounted objective progress `p_T = ∑_{t<T} β_{t:T} (L(w_t) - L(w_{t+1}))`. -/
def objLag (β : ℕ → ℝ) (L : W → ℝ) (w : ℕ → W) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, retProd β t T * (L (w t) - L (w (t + 1)))

/-- Retained response kernel `H_{T,s}(r) = ∑_{t=s+1}^T q_{T,t} r^{t-1-s}` (`eq:response_kernel`). -/
def responseKernel (β : ℕ → ℝ) (r : ℝ) (T s : ℕ) : ℝ :=
  ∑ t ∈ Icc (s + 1) T, weight β T t * r ^ (t - 1 - s)

/-- Weighted powers of `r`: `ρ_T(r) = ∑_{t=0}^T q_{T,t} r^t`. -/
def rhoT (β : ℕ → ℝ) (r : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * r ^ t

/-- Temporal correlation kernel `χ_T(r) = ∑_{s,t=1}^T q_{T,s} q_{T,t} r^{|s-t|}`
(`eq:memory_variance`). -/
def chiT (β : ℕ → ℝ) (r : ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 T, ∑ t ∈ Icc 1 T,
    weight β T s * weight β T t * r ^ (Int.natAbs ((s : ℤ) - t))

/-- Temporal correlation kernel including time zero `χ*_T(r) = ∑_{s,t=0}^T q_{T,s} q_{T,t} r^{|s-t|}`
(`eq:memory_variance`). -/
def chiStar (β : ℕ → ℝ) (r : ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
    weight β T s * weight β T t * r ^ (Int.natAbs ((s : ℤ) - t))

/-- Reindexing helper `∑_{t=1}^T f(t) = ∑_{t<T} f(t+1)`. -/
lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ) :
    ∑ t ∈ Icc 1 T, f t = ∑ t ∈ range T, f (t + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

end

end EMA
