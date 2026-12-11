/-
`thm:historical_learning` (appendix D), pathwise clauses.

Setting. `z = (x, y) ∈ X × Y`, `ν` is any measure on `X × Y` (the paper's `P` or the empirical
measure on `S`). Parameters live in a real inner product space `E` (paper `ℝ^d`), predictions in a
real normed space / inner product space `F` (paper `ℝ^k`). `f x : E → F` is `w ↦ f(x; w)`,
`ℓp : F → Y → ℝ` is the prediction loss, `𝓛_ν(w) = ∫ ℓp(f(x;w), y) dν(x,y)` (`predRisk`).
The history `w : ℕ → E` is arbitrary (in particular the online trajectory), `w̃_T = ema β w T`,
`f̄_T(x) = predAvg β (f x) w T`, `c_T = histMin β w T`.

* `objLag_eq` : `p_T = ∑_{j≤T} q_{T,j} 𝓛(w_j) - 𝓛(w_T)` (telescoping, any `β`, any `𝓛`).
* `objective_gap` : `eq:objective_gap`.
* `predDiversity` : `𝒟_T(ν)` (`eq:prediction_diversity`).
* `prediction_gap` : `eq:prediction_gap` (purely algebraic part, no integrability needed).
* `historical_learning_gap` : first display of the theorem (`eq:historical_learning`).
* `historical_learning_improves` : the strict-improvement sufficient condition.
* `historical_learning_affine` : affine prediction maps give an exact identity.
* `predictive_benefit` : `eq:predictive_benefit`.
-/
import EMA.Generalization.Defs
import EMA.Geometry.PredictiveMemory
import EMA.Geometry.KernelFactors
import EMA.Auxiliary.FirstOrderConvex

namespace EMA

open Finset MeasureTheory

noncomputable section

/-! ### Discounted objective progress -/

section ObjLag

variable {W : Type*}

/-- Telescoping form of `eq:objective_lag`: `p_T = ∑_{j=0}^T q_{T,j} 𝓛(w_j) - 𝓛(w_T)`. -/
theorem objLag_eq (β : ℝ) (L : W → ℝ) (w : ℕ → W) (T : ℕ) :
    objLag β L w T = ∑ j ∈ range (T + 1), weight β T j * L (w j) - L (w T) := by
  induction T with
  | zero => simp [objLag]
  | succ T ih =>
    have h1 : objLag β L w (T + 1) = β * objLag β L w T + β * (L (w T) - L (w (T + 1))) := by
      unfold objLag
      rw [sum_range_succ, mul_sum, show T + 1 - T = 1 by omega, pow_one]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      rw [show T + 1 - t = (T - t) + 1 by have := mem_range.1 ht; omega, pow_succ]
      ring
    have h2 : ∑ j ∈ range (T + 1 + 1), weight β (T + 1) j * L (w j)
        = β * ∑ j ∈ range (T + 1), weight β T j * L (w j) + (1 - β) * L (w (T + 1)) := by
      rw [sum_range_succ, weight_succ_self, mul_sum]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      ring
    rw [h1, ih, h2]
    ring

/-- `eq:objective_gap`: `𝓛(w̃_T) - 𝓛(w_T) = p_T - ∑_t q_{T,t} (𝓛(w_t) - 𝓛(w̃_T))`. -/
theorem objective_gap (β : ℝ) (L : W → ℝ) (w : ℕ → W) (T : ℕ) (wt : W) :
    L wt - L (w T)
      = objLag β L w T - ∑ t ∈ range (T + 1), weight β T t * (L (w t) - L wt) := by
  rw [objLag_eq]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, weight_sum, one_mul]
  ring

end ObjLag

/-- Generic expectation step used for `eq:explicit_predictive_benefit` and
`eq:correlated_predictive_benefit`. If `a c - p ≤ X ≤ b c - p` pathwise, `lo ≤ E c ≤ hi`,
`p̲ ≤ E p ≤ p̄` and `b ≥ 0`, then `a₊ lo - (-a)₊ hi - p̄ ≤ E X ≤ b hi - p̲`. -/
lemma expected_benefit_of_sandwich {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {X c p : Ω → ℝ} (hX : Integrable X μ) (hc : Integrable c μ) (hp : Integrable p μ)
    {a b lo hi pl pu : ℝ} (hb : 0 ≤ b) (hlow : ∀ᵐ ω ∂μ, a * c ω - p ω ≤ X ω)
    (hup : ∀ᵐ ω ∂μ, X ω ≤ b * c ω - p ω) (hlo : lo ≤ ∫ ω, c ω ∂μ) (hhi : ∫ ω, c ω ∂μ ≤ hi)
    (hpl : pl ≤ ∫ ω, p ω ∂μ) (hpu : ∫ ω, p ω ∂μ ≤ pu) :
    max a 0 * lo - pu - max (-a) 0 * hi ≤ ∫ ω, X ω ∂μ ∧ ∫ ω, X ω ∂μ ≤ b * hi - pl := by
  have hL : a * ∫ ω, c ω ∂μ - ∫ ω, p ω ∂μ ≤ ∫ ω, X ω ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hc.const_mul a) hp]
    exact integral_mono_ae ((hc.const_mul a).sub hp) hX hlow
  have hU : ∫ ω, X ω ∂μ ≤ b * ∫ ω, c ω ∂μ - ∫ ω, p ω ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hc.const_mul b) hp]
    exact integral_mono_ae hX ((hc.const_mul b).sub hp) hup
  have hsplit : a = max a 0 - max (-a) 0 := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h1 : max a 0 * lo ≤ max a 0 * ∫ ω, c ω ∂μ :=
    mul_le_mul_of_nonneg_left hlo (le_max_right _ _)
  have h2 : max (-a) 0 * ∫ ω, c ω ∂μ ≤ max (-a) 0 * hi :=
    mul_le_mul_of_nonneg_left hhi (le_max_right _ _)
  have h3 : b * ∫ ω, c ω ∂μ ≤ b * hi := mul_le_mul_of_nonneg_left hhi hb
  constructor
  · have : a * ∫ ω, c ω ∂μ = max a 0 * ∫ ω, c ω ∂μ - max (-a) 0 * ∫ ω, c ω ∂μ := by
      conv_lhs => rw [hsplit]
      ring
    linarith
  · linarith

/-! ### Predictive risks -/

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Normed

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Predictive risk `𝓛_ν(w) = ∫ ℓp(f(x;w), y) dν(x,y)`. -/
def predRisk (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (f : X → E → F) (w : E) : ℝ :=
  ∫ p, ℓp (f p.1 w) p.2 ∂ν

/-- Historical prediction diversity `𝒟_T(ν)` (`eq:prediction_diversity`). -/
def predDiversity (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (f : X → E → F) (β : ℝ) (w : ℕ → E)
    (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * predRisk ν ℓp f (w t)
    - ∫ p, ℓp (predAvg β (f p.1) w T) p.2 ∂ν

/-- Algebraic part of `eq:prediction_gap`:
`𝓛_ν(w̃_T) - 𝓛_ν(w_T) - p_T(ν) + 𝒟_T(ν) = 𝓛_ν(w̃_T) - ∫ ℓp(f̄_T(x), y) dν`. No integrability
is needed. -/
theorem prediction_gap_alg (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (f : X → E → F) (β : ℝ)
    (w : ℕ → E) (T : ℕ) :
    predRisk ν ℓp f (ema β w T) - predRisk ν ℓp f (w T)
        - objLag β (predRisk ν ℓp f) w T + predDiversity ν ℓp f β w T
      = predRisk ν ℓp f (ema β w T) - ∫ p, ℓp (predAvg β (f p.1) w T) p.2 ∂ν := by
  rw [objLag_eq, predDiversity]
  ring

/-- `eq:prediction_gap` (both lines), given integrability of the two integrands of the last
integral. -/
theorem prediction_gap (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (f : X → E → F) (β : ℝ)
    (w : ℕ → E) (T : ℕ)
    (hI1 : Integrable (fun p : X × Y => ℓp (f p.1 (ema β w T)) p.2) ν)
    (hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν) :
    predRisk ν ℓp f (ema β w T) - predRisk ν ℓp f (w T)
        = objLag β (predRisk ν ℓp f) w T
          + (predRisk ν ℓp f (ema β w T)
              - ∑ t ∈ range (T + 1), weight β T t * predRisk ν ℓp f (w t)) ∧
    predRisk ν ℓp f (ema β w T) - predRisk ν ℓp f (w T)
        = objLag β (predRisk ν ℓp f) w T - predDiversity ν ℓp f β w T
          + ∫ p, (ℓp (f p.1 (ema β w T)) p.2 - ℓp (predAvg β (f p.1) w T) p.2) ∂ν := by
  refine ⟨by rw [objLag_eq]; ring, ?_⟩
  rw [integral_sub hI1 hI2]
  have := prediction_gap_alg ν ℓp f β w T
  unfold predRisk at *
  linarith

/-- **`thm:historical_learning`, first display** (`eq:historical_learning`).

Hypotheses: `0 ≤ β ≤ 1`; the global Jacobian condition of `thm:predictive_memory` for every `x`
(derivative `J x z` of `f x` within the convex hull of `{w_0..w_T}`, `M(x)`-Lipschitz there);
`ℓp(·, y)` is `a(x,y)`-Lipschitz on the segment between `f(x; w̃_T)` and `f̄_T(x)`, with
`a ≥ 0`; `m_ν = ∫ a M dν < ∞` (integrability of `a M`); the two integrands
`ℓp(f(x; w̃_T), y)` and `ℓp(f̄_T(x), y)` are integrable. Conclusion:
`|𝓛_ν(w̃_T) - 𝓛_ν(w_T) - p_T(ν) + 𝒟_T(ν)| ≤ m_ν c_T`, and
`m_ν c_T = m_ν (1-β) ∑_{t<T} β^{T-t} φ_t(w̃_t)`. -/
theorem historical_learning_gap {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ν : Measure (X × Y))
    (ℓp : F → Y → ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ) (a : X → Y → ℝ)
    (w : ℕ → E) (T : ℕ)
    (hf : ∀ x, ∀ z ∈ convexHull ℝ (histSet w T),
      HasFDerivWithinAt (f x) (J x z) (convexHull ℝ (histSet w T)) z)
    (hJ : ∀ x, ∀ b ∈ convexHull ℝ (histSet w T), ∀ c ∈ convexHull ℝ (histSet w T),
      ‖J x b - J x c‖ ≤ M x * ‖b - c‖)
    (ha : ∀ x y, 0 ≤ a x y)
    (hℓ : ∀ x y, ∀ p ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
      ∀ q ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
        |ℓp p y - ℓp q y| ≤ a x y * ‖p - q‖)
    (hm : Integrable (fun p : X × Y => a p.1 p.2 * M p.1) ν)
    (hI1 : Integrable (fun p : X × Y => ℓp (f p.1 (ema β w T)) p.2) ν)
    (hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν) :
    |predRisk ν ℓp f (ema β w T) - predRisk ν ℓp f (w T)
        - objLag β (predRisk ν ℓp f) w T + predDiversity ν ℓp f β w T|
      ≤ (∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T ∧
    (∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
      = (∫ p, a p.1 p.2 * M p.1 ∂ν) * ((1 - β) * ∑ t ∈ range T,
          β ^ (T - t) * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t)) := by
  refine ⟨?_, by rw [histMin_closed_form]⟩
  rw [prediction_gap_alg, predRisk, ← integral_sub hI1 hI2]
  have hpt : ∀ p : X × Y, |ℓp (f p.1 (ema β w T)) p.2 - ℓp (predAvg β (f p.1) w T) p.2|
      ≤ a p.1 p.2 * M p.1 * histMin β w T := by
    intro p
    have h1 := hℓ p.1 p.2 _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
    have h2 := (predictive_memory_global hβ0 hβ1 w T (hf p.1) (hJ p.1)).1
    calc _ ≤ a p.1 p.2 * ‖f p.1 (ema β w T) - predAvg β (f p.1) w T‖ := h1
      _ ≤ a p.1 p.2 * (M p.1 * histMin β w T) :=
          mul_le_mul_of_nonneg_left h2 (ha p.1 p.2)
      _ = _ := by ring
  calc |∫ p, (ℓp (f p.1 (ema β w T)) p.2 - ℓp (predAvg β (f p.1) w T) p.2) ∂ν|
      ≤ ∫ p, |ℓp (f p.1 (ema β w T)) p.2 - ℓp (predAvg β (f p.1) w T) p.2| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p, a p.1 p.2 * M p.1 * histMin β w T ∂ν :=
        integral_mono (hI1.sub hI2).abs (hm.mul_const _) hpt
    _ = _ := integral_mul_const _ _

/-- The strict-improvement sufficient condition of `thm:historical_learning`:
if `𝒟_T(ν) > p_T(ν) + m_ν c_T` then `𝓛_ν(w̃_T) < 𝓛_ν(w_T)`. -/
theorem historical_learning_improves {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F)
    (M : X → ℝ) (a : X → Y → ℝ) (w : ℕ → E) (T : ℕ)
    (hf : ∀ x, ∀ z ∈ convexHull ℝ (histSet w T),
      HasFDerivWithinAt (f x) (J x z) (convexHull ℝ (histSet w T)) z)
    (hJ : ∀ x, ∀ b ∈ convexHull ℝ (histSet w T), ∀ c ∈ convexHull ℝ (histSet w T),
      ‖J x b - J x c‖ ≤ M x * ‖b - c‖)
    (ha : ∀ x y, 0 ≤ a x y)
    (hℓ : ∀ x y, ∀ p ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
      ∀ q ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
        |ℓp p y - ℓp q y| ≤ a x y * ‖p - q‖)
    (hm : Integrable (fun p : X × Y => a p.1 p.2 * M p.1) ν)
    (hI1 : Integrable (fun p : X × Y => ℓp (f p.1 (ema β w T)) p.2) ν)
    (hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν)
    (hD : objLag β (predRisk ν ℓp f) w T + (∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
      < predDiversity ν ℓp f β w T) :
    predRisk ν ℓp f (ema β w T) < predRisk ν ℓp f (w T) := by
  have h := (historical_learning_gap hβ0 hβ1 ν ℓp f J M a w T hf hJ ha hℓ hm hI1 hI2).1
  have := (abs_le.mp h).2
  linarith

/-- Affine prediction maps: the expression inside the absolute value of
`thm:historical_learning` is exactly zero (for every real `β`, no integrability needed). -/
theorem historical_learning_affine (ν : Measure (X × Y)) (ℓp : F → Y → ℝ)
    (A : X → E →L[ℝ] F) (b : X → F) (β : ℝ) (w : ℕ → E) (T : ℕ) :
    predRisk ν ℓp (fun x z => A x z + b x) (ema β w T)
        - predRisk ν ℓp (fun x z => A x z + b x) (w T)
        - objLag β (predRisk ν ℓp (fun x z => A x z + b x)) w T
        + predDiversity ν ℓp (fun x z => A x z + b x) β w T = 0 := by
  rw [prediction_gap_alg, predRisk]
  simp_rw [predictive_memory_affine]
  ring

end Normed

/-! ### Two-sided comparison -/

section Inner

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Convex hull of the historical predictions `{f(x; w_0), …, f(x; w_T)}`. -/
def predHull (f : X → E → F) (w : ℕ → E) (T : ℕ) (x : X) : Set F :=
  convexHull ℝ ((fun t => f x (w t)) '' Set.Iic T)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma predAvg_eq_ema (β : ℝ) (g : E → F) (w : ℕ → E) (T : ℕ) :
    predAvg β g w T = ema β (fun t => g (w t)) T := by
  rw [ema_eq_weighted]; rfl

/-- Weighted Jensen sandwich: if `ℓ` satisfies the first-order strong-convexity / smoothness
inequalities at the barycentre on a set containing the points, then
`μ/2 ∑ q ‖P_t - P̄‖² ≤ ∑ q ℓ(P_t) - ℓ(P̄) ≤ H/2 ∑ q ‖P_t - P̄‖²`. -/
lemma weighted_sandwich {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hp : ∑ i ∈ s, p i = 1) (P : ι → F) (ℓ : F → ℝ) (g : F →L[ℝ] ℝ) {μ H : ℝ}
    (hlow : ∀ i ∈ s, μ / 2 * ‖P i - ∑ j ∈ s, p j • P j‖ ^ 2
      ≤ ℓ (P i) - ℓ (∑ j ∈ s, p j • P j) - g (P i - ∑ j ∈ s, p j • P j))
    (hup : ∀ i ∈ s, ℓ (P i) - ℓ (∑ j ∈ s, p j • P j) - g (P i - ∑ j ∈ s, p j • P j)
      ≤ H / 2 * ‖P i - ∑ j ∈ s, p j • P j‖ ^ 2) :
    μ / 2 * ∑ i ∈ s, p i * ‖P i - ∑ j ∈ s, p j • P j‖ ^ 2
        ≤ ∑ i ∈ s, p i * ℓ (P i) - ℓ (∑ j ∈ s, p j • P j) ∧
      ∑ i ∈ s, p i * ℓ (P i) - ℓ (∑ j ∈ s, p j • P j)
        ≤ H / 2 * ∑ i ∈ s, p i * ‖P i - ∑ j ∈ s, p j • P j‖ ^ 2 := by
  set Pb := ∑ j ∈ s, p j • P j with hPb
  have hlin : ∑ i ∈ s, p i * g (P i - Pb) = 0 := by
    have : ∑ i ∈ s, p i • (P i - Pb) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, hPb, sub_self]
    calc ∑ i ∈ s, p i * g (P i - Pb) = g (∑ i ∈ s, p i • (P i - Pb)) := by
          rw [map_sum]; simp only [map_smul, smul_eq_mul]
      _ = 0 := by rw [this, map_zero]
  have hrep : ∑ i ∈ s, p i * ℓ (P i) - ℓ Pb
      = ∑ i ∈ s, p i * (ℓ (P i) - ℓ Pb - g (P i - Pb)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, hlin, sub_zero]
  rw [hrep, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hlow i hi) (hp0 i hi)
    linarith
  · refine sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hup i hi) (hp0 i hi)
    linarith

omit [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma mem_predHull (f : X → E → F) (w : ℕ → E) {T t : ℕ} (ht : t ∈ range (T + 1)) (x : X) :
    f x (w t) ∈ predHull f w T x :=
  subset_convexHull ℝ _ ⟨t, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (mem_range.mp ht)), rfl⟩

omit [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma predAvg_mem_predHull {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (f : X → E → F) (w : ℕ → E)
    (T : ℕ) (x : X) : predAvg β (f x) w T ∈ predHull f w T x :=
  (convex_convexHull ℝ _).sum_mem (fun t _ => weight_nonneg hβ0 hβ1 T t) (weight_sum β T)
    fun t ht => mem_predHull f w ht x

/-- The diversity sandwich in the proof of `thm:historical_learning`:
`μ s̲² c_T ≤ 𝒟_T(ν) ≤ H s̄² c_T`. Hypotheses: `0 ≤ β ≤ 1`, `μ, H ≥ 0`, `0 ≤ s̲`; first-order
`μ`-strong-convexity and `H`-smoothness inequalities of `ℓp(·, y)` on the hull of the historical
predictions (with gradient `gl y q`); predictions `f(·; w_t) ∈ L²(ν_X)`; the sensitivity
condition `eq:historical_prediction_sensitivity` in `L²(ν_X)`, `ν_X = ν.map Prod.fst`;
integrability of `ℓp(f(x; w_t), y)` for `t ≤ T` and of `ℓp(f̄_T(x), y)`. -/
theorem diversity_sandwich {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ν : Measure (X × Y))
    (ℓp : F → Y → ℝ) (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F) (w : ℕ → E) (T : ℕ) {μ H sl su : ℝ}
    (hμ : 0 ≤ μ) (hH : 0 ≤ H) (hsl : 0 ≤ sl)
    (hlow : ∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
      μ / 2 * ‖p - q‖ ^ 2 ≤ ℓp p y - ℓp q y - gl y q (p - q))
    (hup : ∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
      ℓp p y - ℓp q y - gl y q (p - q) ≤ H / 2 * ‖p - q‖ ^ 2)
    (hL2 : ∀ t ≤ T, MemLp (fun x => f x (w t)) 2 (ν.map Prod.fst))
    (hsens : ∀ i ≤ T, ∀ j ≤ T,
      sl * ‖w i - w j‖ ≤ √(∫ x, ‖f x (w i) - f x (w j)‖ ^ 2 ∂(ν.map Prod.fst)) ∧
      √(∫ x, ‖f x (w i) - f x (w j)‖ ^ 2 ∂(ν.map Prod.fst)) ≤ su * ‖w i - w j‖)
    (hIt : ∀ t ≤ T, Integrable (fun p : X × Y => ℓp (f p.1 (w t)) p.2) ν)
    (hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν) :
    μ * sl ^ 2 * histMin β w T ≤ predDiversity ν ℓp f β w T ∧
      predDiversity ν ℓp f β w T ≤ H * su ^ 2 * histMin β w T := by
  set νX := ν.map Prod.fst with hνX
  have hfst : AEMeasurable (Prod.fst : X × Y → X) ν := measurable_fst.aemeasurable
  -- pairwise squared differences
  set Dij : ℕ → ℕ → X → ℝ := fun i j x => ‖f x (w i) - f x (w j)‖ ^ 2 with hDij
  have hDint : ∀ i ≤ T, ∀ j ≤ T, Integrable (Dij i j) νX := fun i hi j hj =>
    ((hL2 i hi).sub (hL2 j hj)).integrable_norm_pow (by norm_num)
  have hDintν : ∀ i ≤ T, ∀ j ≤ T, Integrable (fun p : X × Y => Dij i j p.1) ν := fun i hi j hj =>
    (integrable_map_measure (hDint i hi j hj).aestronglyMeasurable hfst).mp (hDint i hi j hj)
  have hDeq : ∀ i ≤ T, ∀ j ≤ T, ∫ p, Dij i j p.1 ∂ν = ∫ x, Dij i j x ∂νX := fun i hi j hj =>
    (integral_map hfst (hDint i hi j hj).aestronglyMeasurable).symm
  -- pointwise variance `V(x) = ∑ q ‖P_t - P̄‖²`
  set V : X → ℝ := fun x => ∑ t ∈ range (T + 1), weight β T t
      * ‖f x (w t) - predAvg β (f x) w T‖ ^ 2 with hV
  have hVpair : ∀ x, V x = (1 / 2) * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * Dij i j x := by
    intro x
    have h := two_histMin_pairwise β (fun t => f x (w t)) T
    rw [histMin_eq, ← predAvg_eq_ema] at h
    simp only [hV, hDij]
    linarith
  have hinner : ∀ i ∈ range (T + 1), Integrable (fun p : X × Y => ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * Dij i j p.1) ν := by
    intro i hi
    refine integrable_finsetSum _ fun j hj => ?_
    exact (hDintν i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j
      (Nat.lt_succ_iff.mp (mem_range.mp hj))).const_mul _
  have hsumint : Integrable (fun p : X × Y => ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * Dij i j p.1) ν :=
    integrable_finsetSum _ hinner
  have hVfun : (fun p : X × Y => V p.1) = fun p => (1 / 2) * ∑ i ∈ range (T + 1),
      ∑ j ∈ range (T + 1), weight β T i * weight β T j * Dij i j p.1 :=
    funext fun p => hVpair p.1
  have hVint : Integrable (fun p : X × Y => V p.1) ν := by
    rw [hVfun]; exact hsumint.const_mul _
  have hVintegral : ∫ p, V p.1 ∂ν = (1 / 2) * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * ∫ x, Dij i j x ∂νX := by
    rw [hVfun, integral_const_mul, integral_finsetSum _ hinner]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [integral_finsetSum _ fun j hj => (hDintν i hi' j
        (Nat.lt_succ_iff.mp (mem_range.mp hj))).const_mul _]
    refine sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, hDeq i hi' j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  -- `c_T` in pairwise form
  have hc : histMin β w T = (1 / 4) * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
      weight β T i * weight β T j * ‖w i - w j‖ ^ 2 := by
    have := two_histMin_pairwise β w T; linarith
  -- squared sensitivity
  have hsq : ∀ i ≤ T, ∀ j ≤ T, sl ^ 2 * ‖w i - w j‖ ^ 2 ≤ ∫ x, Dij i j x ∂νX ∧
      ∫ x, Dij i j x ∂νX ≤ su ^ 2 * ‖w i - w j‖ ^ 2 := by
    intro i hi j hj
    obtain ⟨h1, h2⟩ := hsens i hi j hj
    have h0 : 0 ≤ ∫ x, Dij i j x ∂νX := integral_nonneg fun x => sq_nonneg _
    have hs := Real.sq_sqrt h0
    constructor
    · have := pow_le_pow_left₀ (mul_nonneg hsl (norm_nonneg _)) h1 2
      rw [mul_pow, hs] at this; exact this
    · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rw [mul_pow, hs] at this; exact this
  have hw0 : ∀ i j, 0 ≤ weight β T i * weight β T j := fun i j =>
    mul_nonneg (weight_nonneg hβ0 hβ1 T i) (weight_nonneg hβ0 hβ1 T j)
  have hVlo : μ * sl ^ 2 * histMin β w T ≤ μ / 2 * ∫ p, V p.1 ∂ν := by
    rw [hVintegral, hc]
    have : sl ^ 2 * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
        weight β T i * weight β T j * ‖w i - w j‖ ^ 2
        ≤ ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          weight β T i * weight β T j * ∫ x, Dij i j x ∂νX := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have := (hsq i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j
        (Nat.lt_succ_iff.mp (mem_range.mp hj))).1
      nlinarith [hw0 i j]
    nlinarith
  have hVup : H / 2 * ∫ p, V p.1 ∂ν ≤ H * su ^ 2 * histMin β w T := by
    rw [hVintegral, hc]
    have : ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          weight β T i * weight β T j * ∫ x, Dij i j x ∂νX
        ≤ su ^ 2 * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          weight β T i * weight β T j * ‖w i - w j‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have := (hsq i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j
        (Nat.lt_succ_iff.mp (mem_range.mp hj))).2
      nlinarith [hw0 i j]
    nlinarith
  -- pointwise sandwich and integration
  have hpt : ∀ p : X × Y,
      μ / 2 * V p.1 ≤ ∑ t ∈ range (T + 1), weight β T t * ℓp (f p.1 (w t)) p.2
          - ℓp (predAvg β (f p.1) w T) p.2 ∧
      ∑ t ∈ range (T + 1), weight β T t * ℓp (f p.1 (w t)) p.2
          - ℓp (predAvg β (f p.1) w T) p.2 ≤ H / 2 * V p.1 := by
    intro p
    have hPb : predAvg β (f p.1) w T = ∑ j ∈ range (T + 1), weight β T j • f p.1 (w j) := rfl
    have hmem := fun t (ht : t ∈ range (T + 1)) => mem_predHull f w ht p.1
    have hbar := predAvg_mem_predHull hβ0 hβ1 f w T p.1
    have h := weighted_sandwich (range (T + 1)) (weight β T)
      (fun t _ => weight_nonneg hβ0 hβ1 T t) (weight_sum β T) (fun t => f p.1 (w t))
      (fun q => ℓp q p.2) (gl p.2 (predAvg β (f p.1) w T)) (μ := μ) (H := H)
      (fun i hi => by rw [← hPb]; exact hlow p.1 p.2 _ (hmem i hi) _ hbar)
      (fun i hi => by rw [← hPb]; exact hup p.1 p.2 _ (hmem i hi) _ hbar)
    rw [← hPb] at h
    exact h
  have hsumI : Integrable (fun p : X × Y => ∑ t ∈ range (T + 1),
      weight β T t * ℓp (f p.1 (w t)) p.2) ν :=
    integrable_finsetSum _ fun t ht =>
      (hIt t (Nat.lt_succ_iff.mp (mem_range.mp ht))).const_mul _
  have hDiv : predDiversity ν ℓp f β w T = ∫ p, (∑ t ∈ range (T + 1),
      weight β T t * ℓp (f p.1 (w t)) p.2 - ℓp (predAvg β (f p.1) w T) p.2) ∂ν := by
    rw [integral_sub hsumI hI2, integral_finsetSum _ fun t ht =>
      (hIt t (Nat.lt_succ_iff.mp (mem_range.mp ht))).const_mul _, predDiversity]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [integral_const_mul, predRisk]
  constructor
  · refine hVlo.trans ?_
    rw [hDiv, ← integral_const_mul]
    exact integral_mono (hVint.const_mul _) (hsumI.sub hI2) fun p => (hpt p).1
  · refine le_trans ?_ hVup
    rw [hDiv, ← integral_const_mul]
    exact integral_mono (hsumI.sub hI2) (hVint.const_mul _) fun p => (hpt p).2

/-- The two-sided comparison conditions of `thm:historical_learning` (first and second
paragraph) for a fixed history `w`, measure `ν` and horizon `T`, bundled for reuse in
`thm:correlated_predictive_benefit`. Every field is a hypothesis stated in the theorem. -/
structure ComparisonConditions (β : ℝ) (ν : Measure (X × Y)) (ℓp : F → Y → ℝ)
    (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ) (a : X → Y → ℝ)
    (μ H sl su : ℝ) (w : ℕ → E) (T : ℕ) : Prop where
  /-- global Jacobian condition of `thm:predictive_memory` with constant `M(x)` -/
  hf : ∀ x, ∀ z ∈ convexHull ℝ (histSet w T),
    HasFDerivWithinAt (f x) (J x z) (convexHull ℝ (histSet w T)) z
  hJ : ∀ x, ∀ b ∈ convexHull ℝ (histSet w T), ∀ c ∈ convexHull ℝ (histSet w T),
    ‖J x b - J x c‖ ≤ M x * ‖b - c‖
  /-- `ℓp(·,y)` is `a(x,y)`-Lipschitz on the segment between `f(x;w̃_T)` and `f̄_T(x)` -/
  ha : ∀ x y, 0 ≤ a x y
  hℓ : ∀ x y, ∀ p ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
    ∀ q ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
      |ℓp p y - ℓp q y| ≤ a x y * ‖p - q‖
  /-- `m_ν < ∞` -/
  hm : Integrable (fun p : X × Y => a p.1 p.2 * M p.1) ν
  /-- `μ`-strong convexity and `H`-smoothness of `ℓp(·,y)` on the prediction hull -/
  hμ : 0 ≤ μ
  hH : 0 ≤ H
  hlow : ∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
    μ / 2 * ‖p - q‖ ^ 2 ≤ ℓp p y - ℓp q y - gl y q (p - q)
  hup : ∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
    ℓp p y - ℓp q y - gl y q (p - q) ≤ H / 2 * ‖p - q‖ ^ 2
  /-- `eq:historical_prediction_sensitivity` with `0 ≤ s̲` -/
  hsl : 0 ≤ sl
  hL2 : ∀ t ≤ T, MemLp (fun x => f x (w t)) 2 (ν.map Prod.fst)
  hsens : ∀ i ≤ T, ∀ j ≤ T,
    sl * ‖w i - w j‖ ≤ √(∫ x, ‖f x (w i) - f x (w j)‖ ^ 2 ∂(ν.map Prod.fst)) ∧
    √(∫ x, ‖f x (w i) - f x (w j)‖ ^ 2 ∂(ν.map Prod.fst)) ≤ su * ‖w i - w j‖
  /-- finiteness of the displayed integrals -/
  hIt : ∀ t ≤ T, Integrable (fun p : X × Y => ℓp (f p.1 (w t)) p.2) ν
  hI1 : Integrable (fun p : X × Y => ℓp (f p.1 (ema β w T)) p.2) ν
  hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν

/-- **`thm:historical_learning`, `eq:predictive_benefit`**:
`(μ s̲² - m_ν) c_T - p_T(ν) ≤ 𝓛_ν(w_T) - 𝓛_ν(w̃_T) ≤ (H s̄² + m_ν) c_T - p_T(ν)`. -/
theorem predictive_benefit {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {ν : Measure (X × Y)}
    {ℓp : F → Y → ℝ} {gl : Y → F → F →L[ℝ] ℝ} {f : X → E → F} {J : X → E → E →L[ℝ] F} {M : X → ℝ}
    {a : X → Y → ℝ} {μ H sl su : ℝ} {w : ℕ → E} {T : ℕ}
    (hC : ComparisonConditions β ν ℓp gl f J M a μ H sl su w T) :
    (μ * sl ^ 2 - ∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
        - objLag β (predRisk ν ℓp f) w T
      ≤ predRisk ν ℓp f (w T) - predRisk ν ℓp f (ema β w T) ∧
    predRisk ν ℓp f (w T) - predRisk ν ℓp f (ema β w T)
      ≤ (H * su ^ 2 + ∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
        - objLag β (predRisk ν ℓp f) w T := by
  have h1 := (historical_learning_gap hβ0 hβ1 ν ℓp f J M a w T hC.hf hC.hJ hC.ha hC.hℓ hC.hm
    hC.hI1 hC.hI2).1
  have h2 := diversity_sandwich hβ0 hβ1 ν ℓp gl f w T hC.hμ hC.hH hC.hsl hC.hlow hC.hup hC.hL2
    hC.hsens hC.hIt hC.hI2
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  constructor <;> nlinarith [h2.1, h2.2]

/-- The fields `hlow`, `hup` of `ComparisonConditions` follow from the paper's hypothesis
"`ℓp(·,y)` is differentiable, `μ`-strongly convex and `H`-smooth on the convex hull of the
historical predictions", read as Mathlib's `StrongConvexOn` plus an `H`-Lipschitz derivative
within the hull. -/
theorem comparison_firstOrder_of_strongConvex {ℓp : F → Y → ℝ} {gl : Y → F → F →L[ℝ] ℝ}
    {f : X → E → F} {w : ℕ → E} {T : ℕ} {μ H : ℝ}
    (hsc : ∀ x y, StrongConvexOn (predHull f w T x) μ (fun p => ℓp p y))
    (hd : ∀ x y, ∀ z ∈ predHull f w T x,
      HasFDerivWithinAt (fun p => ℓp p y) (gl y z) (predHull f w T x) z)
    (hL : ∀ x y, ∀ b ∈ predHull f w T x, ∀ c ∈ predHull f w T x,
      ‖gl y b - gl y c‖ ≤ H * ‖b - c‖) :
    (∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
      μ / 2 * ‖p - q‖ ^ 2 ≤ ℓp p y - ℓp q y - gl y q (p - q)) ∧
    (∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
      ℓp p y - ℓp q y - gl y q (p - q) ≤ H / 2 * ‖p - q‖ ^ 2) :=
  ⟨fun x y p hp q hq => (firstOrder_of_strongConvex_smooth (hsc x y) (gl y) (hd x y) (hL x y)
      p hp q hq).1,
    fun x y p hp q hq => (firstOrder_of_strongConvex_smooth (hsc x y) (gl y) (hd x y) (hL x y)
      p hp q hq).2⟩

end Inner

end

end EMA
