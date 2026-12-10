/-
`thm:predictive_memory` (appendix C): global and local predictive representation.

Fix the input `x`; `f : E → F` is `w ↦ f(x; w)` (paper: `F = ℝ^k`, here any real normed space;
`E` is any real inner product space, paper `ℝ^d`), `J : E → (E →L[ℝ] F)` is its parameter
Jacobian. `predAvg β f w T = f̄_T = ∑_{t=0}^T q_{T,t} f(w_t)` (`eq:prediction_average`).

* `weighted_taylor_le` : `‖∑ pᵢ f(xᵢ) - f(x̄)‖ ≤ M/2 ∑ pᵢ ‖xᵢ - x̄‖²` (nonnegative weights).
* `predictive_memory_global` : `eq:predictive_memory`.
* `predictive_memory_sharp`  : equality for `f(w) = M‖w‖²/2` (scalar predictions).
* `predictive_memory_affine` : zero discrepancy for affine `f`.
* `predictive_memory_local`  : `eq:local_prediction_error` (`eq:prediction_step_defect`,
  `eq:prediction_step_bound`, `eq:prediction_defect_restart` with `T₀ = 0`).
* `predictive_memory` : the assembled lemma.
-/
import EMA.Auxiliary.Taylor
import EMA.Geometry.HistoricalPotential

namespace EMA

open Finset

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Historical prediction average `f̄_T(x) = ∑_{t=0}^T q_{T,t} f(x; w_t)`. -/
def predAvg (β : ℝ) (f : E → F) (w : ℕ → E) (T : ℕ) : F :=
  ∑ t ∈ range (T + 1), weight β T t • f (w t)

/-- The history `{w_0, …, w_T}`. -/
def histSet (w : ℕ → E) (T : ℕ) : Set E := w '' Set.Iic T

/-- Scalar quadratic model `f(w) = M‖w‖²/2` and its Jacobian `v ↦ M⟪w, v⟫`. -/
def sqModel (M : ℝ) (z : E) : ℝ := M / 2 * ‖z‖ ^ 2

def sqModelJac (M : ℝ) (z : E) : E →L[ℝ] ℝ := M • innerSL ℝ z

lemma ema_mem_convexHull {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ) :
    ema β w T ∈ convexHull ℝ (histSet w T) := by
  rw [ema_eq_weighted]
  exact (convex_convexHull ℝ _).sum_mem (fun t _ => weight_nonneg hβ0 hβ1 T t) (weight_sum β T)
    fun t ht => subset_convexHull ℝ _
      ⟨t, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (mem_range.mp ht)), rfl⟩

lemma mem_convexHull_histSet (w : ℕ → E) {T t : ℕ} (ht : t ∈ range (T + 1)) :
    w t ∈ convexHull ℝ (histSet w T) :=
  subset_convexHull ℝ _ ⟨t, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (mem_range.mp ht)), rfl⟩

/-- Weighted Taylor estimate around the barycentre. -/
theorem weighted_taylor_le {ι : Type*} (s : Finset ι) (p : ι → ℝ) (x : ι → E)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp : ∑ i ∈ s, p i = 1) {f : E → F} {J : E → E →L[ℝ] F}
    {S : Set E} {M : ℝ} (hf : ∀ z ∈ S, HasFDerivWithinAt f (J z) S z)
    (hJ : ∀ a ∈ S, ∀ b ∈ S, ‖J a - J b‖ ≤ M * ‖a - b‖)
    (hseg : ∀ i ∈ s, segment ℝ (∑ j ∈ s, p j • x j) (x i) ⊆ S) :
    ‖∑ i ∈ s, p i • f (x i) - f (∑ j ∈ s, p j • x j)‖
      ≤ M / 2 * ∑ i ∈ s, p i * ‖x i - ∑ j ∈ s, p j • x j‖ ^ 2 := by
  set xb := ∑ j ∈ s, p j • x j with hxb
  have hzero : ∑ i ∈ s, p i • (x i - xb) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, hxb, sub_self]
  have h0 : ∑ i ∈ s, p i • J xb (x i - xb) = 0 := by
    calc ∑ i ∈ s, p i • J xb (x i - xb) = J xb (∑ i ∈ s, p i • (x i - xb)) := by
          rw [map_sum]; simp only [map_smul]
      _ = 0 := by rw [hzero, map_zero]
  have hrepr : ∑ i ∈ s, p i • f (x i) - f xb
      = ∑ i ∈ s, p i • (f (x i) - f xb - J xb (x i - xb)) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, h0, sub_zero]
  rw [hrepr, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 i hi)]
  have := taylor_remainder_le hf hJ (hseg i hi)
  calc p i * ‖f (x i) - f xb - J xb (x i - xb)‖ ≤ p i * (M / 2 * ‖x i - xb‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this (hp0 i hi)
    _ = M / 2 * (p i * ‖x i - xb‖ ^ 2) := by ring

lemma histMin_eq (β : ℝ) (w : ℕ → E) (T : ℕ) :
    histMin β w T = (1 / 2) * ∑ t ∈ range (T + 1), weight β T t * ‖w t - ema β w T‖ ^ 2 := by
  unfold histMin histPot
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [quadPot_id, norm_sub_rev]; ring

lemma histMin_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ) :
    0 ≤ histMin β w T := by
  rw [histMin_eq]
  exact mul_nonneg (by norm_num)
    (sum_nonneg fun t _ => mul_nonneg (weight_nonneg hβ0 hβ1 T t) (sq_nonneg _))

lemma histMin_closed_form (β : ℝ) (w : ℕ → E) (T : ℕ) :
    histMin β w T
      = (1 - β) * ∑ t ∈ range T, β ^ (T - t) * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t) :=
  histPot_ema_closed_form β isSymmetric_id w T

/-- Global clause of `thm:predictive_memory` (`eq:predictive_memory`). -/
theorem predictive_memory_global {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ)
    {f : E → F} {J : E → E →L[ℝ] F} {M : ℝ}
    (hf : ∀ z ∈ convexHull ℝ (histSet w T),
      HasFDerivWithinAt f (J z) (convexHull ℝ (histSet w T)) z)
    (hJ : ∀ a ∈ convexHull ℝ (histSet w T), ∀ b ∈ convexHull ℝ (histSet w T),
      ‖J a - J b‖ ≤ M * ‖a - b‖) :
    ‖f (ema β w T) - predAvg β f w T‖ ≤ M * histMin β w T ∧
      M * histMin β w T
        = M * ((1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t)) := by
  refine ⟨?_, by rw [histMin_closed_form]⟩
  have hseg : ∀ t ∈ range (T + 1),
      segment ℝ (∑ j ∈ range (T + 1), weight β T j • w j) (w t) ⊆ convexHull ℝ (histSet w T) := by
    intro t ht
    rw [← ema_eq_weighted]
    exact (convex_convexHull ℝ _).segment_subset (ema_mem_convexHull hβ0 hβ1 w T)
      (mem_convexHull_histSet w ht)
  have h := weighted_taylor_le (range (T + 1)) (weight β T) w
    (fun t _ => weight_nonneg hβ0 hβ1 T t) (weight_sum β T) hf hJ hseg
  rw [← ema_eq_weighted β w T, norm_sub_rev] at h
  unfold predAvg
  calc _ ≤ _ := h
    _ = M * histMin β w T := by rw [histMin_eq]; ring

/-- Sharpness for scalar predictions: `f(w) = M‖w‖²/2` has `M`-Lipschitz Jacobian on all of `E`
and `f̄_T - f(w̃_T) = M c_T` exactly. -/
theorem predictive_memory_sharp {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ)
    {M : ℝ} (hM : 0 ≤ M) :
    (∀ z : E, HasFDerivAt (sqModel M) (sqModelJac M z) z) ∧
    (∀ a b : E, ‖sqModelJac M a - sqModelJac M b‖ ≤ M * ‖a - b‖) ∧
    predAvg β (sqModel M) w T - sqModel M (ema β w T) = M * histMin β w T ∧
    ‖sqModel M (ema β w T) - predAvg β (sqModel M) w T‖ = M * histMin β w T := by
  have hval : predAvg β (sqModel M) w T - sqModel M (ema β w T) = M * histMin β w T := by
    have h := weighted_quadPot_shift (range (T + 1)) (weight β T) w (weight_sum β T)
      isSymmetric_id (0 : E)
    rw [← ema_eq_weighted] at h
    simp only [quadPot_id, zero_sub, norm_neg] at h
    unfold predAvg sqModel histMin histPot
    simp only [quadPot_id, smul_eq_mul] at h ⊢
    have e1 : ∑ t ∈ range (T + 1), weight β T t * (M / 2 * ‖w t‖ ^ 2)
        = M * ∑ t ∈ range (T + 1), weight β T t * (1 / 2 * ‖w t‖ ^ 2) := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    rw [e1, h]; ring
  refine ⟨fun z => ?_, fun a b => ?_, hval, ?_⟩
  · have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (M / 2)
    have hJ : (M / 2) • ((2 : ℕ) • innerSL ℝ z) = sqModelJac M z := by
      ext v
      simp only [sqModelJac, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
    rw [hJ] at h
    exact h
  · have hJ : sqModelJac M a - sqModelJac M b = M • innerSL ℝ (a - b) := by
      ext v
      simp only [sqModelJac, _root_.sub_apply, _root_.smul_apply, innerSL_apply_apply,
        smul_eq_mul, inner_sub_left]
      ring
    rw [hJ, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonneg hM]
  · rw [norm_sub_rev, hval, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg hM (histMin_nonneg hβ0 hβ1 w T)

/-- Affine models: the discrepancy is zero (any `β`). -/
theorem predictive_memory_affine (β : ℝ) (w : ℕ → E) (T : ℕ) (A : E →L[ℝ] F) (b : F) :
    predAvg β (fun z => A z + b) w T = A (ema β w T) + b := by
  unfold predAvg
  rw [ema_eq_weighted, map_sum]
  simp only [smul_add, sum_add_distrib, ← sum_smul, weight_sum, one_smul, map_smul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma predAvg_succ (β : ℝ) (f : E → F) (w : ℕ → E) (T : ℕ) :
    predAvg β f w (T + 1) = β • predAvg β f w T + (1 - β) • f (w (T + 1)) := by
  unfold predAvg
  rw [sum_range_succ (n := T + 1), weight_succ_self, smul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht)), smul_smul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp] lemma predAvg_zero (β : ℝ) (f : E → F) (w : ℕ → E) : predAvg β f w 0 = f (w 0) := by
  simp [predAvg]

/-- `eq:prediction_step_bound`: two-point estimate on the segment `[w̃_t, w_{t+1}]`. -/
theorem prediction_step_bound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (t : ℕ)
    {f : E → F} {J : E → E →L[ℝ] F} {M : ℝ}
    (hf : ∀ z ∈ segment ℝ (ema β w t) (w (t + 1)),
      HasFDerivWithinAt f (J z) (segment ℝ (ema β w t) (w (t + 1))) z)
    (hJ : ∀ a ∈ segment ℝ (ema β w t) (w (t + 1)), ∀ b ∈ segment ℝ (ema β w t) (w (t + 1)),
      ‖J a - J b‖ ≤ M * ‖a - b‖) :
    ‖β • f (ema β w t) + (1 - β) • f (w (t + 1)) - f (ema β w (t + 1))‖
      ≤ β * (1 - β) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t) := by
  set a := ema β w t
  set b := w (t + 1)
  set x := ema β w (t + 1)
  set S := segment ℝ a b
  have hx : x = β • a + (1 - β) • b := ema_succ β w t
  have hxS : x ∈ S := ⟨β, 1 - β, hβ0, by linarith, by ring, hx.symm⟩
  have haS : a ∈ S := left_mem_segment ℝ a b
  have hbS : b ∈ S := right_mem_segment ℝ a b
  have h1 := taylor_remainder_le hf hJ ((convex_segment a b).segment_subset hxS haS)
  have h2 := taylor_remainder_le hf hJ ((convex_segment a b).segment_subset hxS hbS)
  have hz : β • (a - x) + (1 - β) • (b - x) = 0 := by rw [hx]; module
  have hrepr : β • f a + (1 - β) • f b - f x
      = β • (f a - f x - J x (a - x)) + (1 - β) • (f b - f x - J x (b - x)) := by
    have : J x (β • (a - x) + (1 - β) • (b - x)) = 0 := by rw [hz, map_zero]
    rw [map_add, map_smul, map_smul] at this
    rw [smul_sub, smul_sub, smul_sub, smul_sub]
    calc β • f a + (1 - β) • f b - f x
        = β • f a - β • f x - β • J x (a - x) + ((1 - β) • f b - (1 - β) • f x
            - (1 - β) • J x (b - x)) + (β • J x (a - x) + (1 - β) • J x (b - x)) := by module
      _ = _ := by rw [this, add_zero]
  have ha : a - x = (1 - β) • (a - b) := by rw [hx]; module
  have hb : b - x = β • (b - a) := by rw [hx]; module
  rw [hrepr]
  calc ‖β • (f a - f x - J x (a - x)) + (1 - β) • (f b - f x - J x (b - x))‖
      ≤ β * ‖f a - f x - J x (a - x)‖ + (1 - β) * ‖f b - f x - J x (b - x)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ0,
          abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
    _ ≤ β * (M / 2 * ‖a - x‖ ^ 2) + (1 - β) * (M / 2 * ‖b - x‖ ^ 2) := by
        gcongr
    _ = β * (1 - β) * M * phi (ContinuousLinearMap.id ℝ E) w t a := by
        rw [ha, hb, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hβ0, abs_of_nonneg (by linarith : 0 ≤ 1 - β), norm_sub_rev b a]
        simp only [phi, quadPot_id]
        ring

/-- Local clause of `thm:predictive_memory` (`eq:local_prediction_error`). The Jacobian is only
required on the segments `[w̃_t, w_{t+1}]`, `0 ≤ t < T`, with segment-wise constants `M_t`. -/
theorem predictive_memory_local {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ)
    {f : E → F} {J : E → E →L[ℝ] F} {M : ℕ → ℝ}
    (hf : ∀ t < T, ∀ z ∈ segment ℝ (ema β w t) (w (t + 1)),
      HasFDerivWithinAt f (J z) (segment ℝ (ema β w t) (w (t + 1))) z)
    (hJ : ∀ t < T, ∀ a ∈ segment ℝ (ema β w t) (w (t + 1)),
      ∀ b ∈ segment ℝ (ema β w t) (w (t + 1)), ‖J a - J b‖ ≤ M t * ‖a - b‖) :
    ‖predAvg β f w T - f (ema β w T)‖
      ≤ (1 - β) * ∑ t ∈ range T,
          β ^ (T - t) * M t * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t) := by
  set φ := fun t => phi (ContinuousLinearMap.id ℝ E) w t (ema β w t)
  have key : ∀ n, n ≤ T → ‖predAvg β f w n - f (ema β w n)‖
      ≤ (1 - β) * ∑ t ∈ range n, β ^ (n - t) * M t * φ t := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ih := ih (by omega)
      have hstep := prediction_step_bound hβ0 hβ1 w n (hf n (by omega)) (hJ n (by omega))
      have hrec : predAvg β f w (n + 1) - f (ema β w (n + 1))
          = β • (predAvg β f w n - f (ema β w n))
            + (β • f (ema β w n) + (1 - β) • f (w (n + 1)) - f (ema β w (n + 1))) := by
        rw [predAvg_succ]; module
      rw [hrec]
      have hS : ∑ t ∈ range n, β ^ (n + 1 - t) * M t * φ t
          = β * ∑ t ∈ range n, β ^ (n - t) * M t * φ t := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        rw [show n + 1 - t = (n - t) + 1 by have := mem_range.mp ht; omega, pow_succ]; ring
      calc ‖β • (predAvg β f w n - f (ema β w n))
              + (β • f (ema β w n) + (1 - β) • f (w (n + 1)) - f (ema β w (n + 1)))‖
          ≤ β * ‖predAvg β f w n - f (ema β w n)‖
            + ‖β • f (ema β w n) + (1 - β) • f (w (n + 1)) - f (ema β w (n + 1))‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]
        _ ≤ β * ((1 - β) * ∑ t ∈ range n, β ^ (n - t) * M t * φ t)
            + β * (1 - β) * M n * φ n := by gcongr
        _ = (1 - β) * ∑ t ∈ range (n + 1), β ^ (n + 1 - t) * M t * φ t := by
            rw [sum_range_succ, hS, show n + 1 - n = 1 by omega, pow_one]; ring
  exact key T le_rfl

/-- Sharpness of the local estimate when all `M_t = M`: equality for `f(w) = M‖w‖²/2`. -/
theorem predictive_memory_local_sharp {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E) (T : ℕ)
    {M : ℝ} (hM : 0 ≤ M) :
    ‖predAvg β (sqModel M) w T - sqModel M (ema β w T)‖
      = (1 - β) * ∑ t ∈ range T,
          β ^ (T - t) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t) := by
  obtain ⟨-, -, hval, -⟩ := predictive_memory_sharp hβ0 hβ1 w T hM
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (histMin_nonneg hβ0 hβ1 w T)),
    histMin_closed_form, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- **`thm:predictive_memory`** (appendix C). `E` real inner product space (paper `ℝ^d`), `F`
real normed space (paper `ℝ^k`), `0 < β < 1`, any history `w` (e.g. the online trajectory),
`T ≥ 0`, the input `x` is fixed and suppressed. Clauses:
(1) global: if `f` has derivative `J z` (within the convex hull of `{w_0,…,w_T}`) at every point
of the hull and `J` is `M`-Lipschitz in operator norm on the hull, then
`‖f(w̃_T) - f̄_T‖ ≤ M c_T = M (1-β) ∑_{t<T} β^{T-t} φ_t(w̃_t)`;
(2) sharpness, scalar predictions: `f = M‖·‖²/2` satisfies the hypotheses with constant `M` and
attains equality;
(3) affine `f`: zero discrepancy;
(4) local: with `J` only `M_t`-Lipschitz on `[w̃_t, w_{t+1}]`, `0 ≤ t < T`,
`‖f̄_T - f(w̃_T)‖ ≤ (1-β) ∑_{t<T} β^{T-t} M_t φ_t(w̃_t)`;
(5) the local estimate is an equality for `f = M‖·‖²/2` (all `M_t = M`). -/
theorem predictive_memory {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℕ → E) (T : ℕ) :
    (∀ (f : E → F) (J : E → E →L[ℝ] F) (M : ℝ),
      (∀ z ∈ convexHull ℝ (histSet w T),
        HasFDerivWithinAt f (J z) (convexHull ℝ (histSet w T)) z) →
      (∀ a ∈ convexHull ℝ (histSet w T), ∀ b ∈ convexHull ℝ (histSet w T),
        ‖J a - J b‖ ≤ M * ‖a - b‖) →
      ‖f (ema β w T) - predAvg β f w T‖ ≤ M * histMin β w T ∧
        M * histMin β w T
          = M * ((1 - β) * ∑ t ∈ range T,
              β ^ (T - t) * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t))) ∧
    (∀ M : ℝ, 0 ≤ M →
      (∀ z : E, HasFDerivAt (sqModel M) (sqModelJac M z) z) ∧
      (∀ a b : E, ‖sqModelJac M a - sqModelJac M b‖ ≤ M * ‖a - b‖) ∧
      ‖sqModel M (ema β w T) - predAvg β (sqModel M) w T‖ = M * histMin β w T) ∧
    (∀ (A : E →L[ℝ] F) (b : F), predAvg β (fun z => A z + b) w T = A (ema β w T) + b) ∧
    (∀ (f : E → F) (J : E → E →L[ℝ] F) (M : ℕ → ℝ),
      (∀ t < T, ∀ z ∈ segment ℝ (ema β w t) (w (t + 1)),
        HasFDerivWithinAt f (J z) (segment ℝ (ema β w t) (w (t + 1))) z) →
      (∀ t < T, ∀ a ∈ segment ℝ (ema β w t) (w (t + 1)),
        ∀ b ∈ segment ℝ (ema β w t) (w (t + 1)), ‖J a - J b‖ ≤ M t * ‖a - b‖) →
      ‖predAvg β f w T - f (ema β w T)‖
        ≤ (1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * M t * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t)) ∧
    (∀ M : ℝ, 0 ≤ M →
      ‖predAvg β (sqModel M) w T - sqModel M (ema β w T)‖
        = (1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t)) :=
  ⟨fun _ _ _ hf hJ => predictive_memory_global hβ0.le hβ1.le w T hf hJ,
    fun _ hM => let h := predictive_memory_sharp hβ0.le hβ1.le w T hM; ⟨h.1, h.2.1, h.2.2.2⟩,
    fun A b => predictive_memory_affine β w T A b,
    fun _ _ _ hf hJ => predictive_memory_local hβ0.le hβ1.le w T hf hJ,
    fun _ hM => predictive_memory_local_sharp hβ0.le hβ1.le w T hM⟩

end

end EMA
