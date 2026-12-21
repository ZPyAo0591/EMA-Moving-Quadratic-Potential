/-
Deterministic core of `thm:potential_stability` (appendix D).

For two histories `w` (trained on `S`) and `v` (trained on `S_i`) in a real inner product space
`W`, with `d_t = w_t - v_t` and `d̃_t = w̃_t - ṽ_t = ema β d t`:

* `perturbation_potential` : the perturbation specialization of (A.3) and (A.13),
  `d̃_{t+1} = β d̃_t + (1-β) d_{t+1} = d̃_t - (1-β) ∇ψ_t(d̃_t)` with `ψ_t(z) = ‖z - d_{t+1}‖²/2`.
* `perturbation_energy` : `eq:perturbation_energy` (all three forms).
* `weighted_cs` : weighted Cauchy–Schwarz `∑ q a b ≤ √(∑ q a²) √(∑ q b²)`.
* `representation_defect_le` : the pathwise estimate behind `eq:generalization_memory`,
  `|F(1) - F(0)| ≤ L/√2 (√c_T + √c_{T,i}) (∑_t q ‖d_t‖²)^{1/2}` with
  `F(s) = ℓ(ṽ_T + s d̃_T) - ∑_t q ℓ(v_t + s d_t)`, for any convex set containing both histories on
  which `ℓ` has an `L`-Lipschitz derivative (in particular the convex hull of the two histories).
-/
import EMA.Generalization.CorrelatedHistory
import EMA.Geometry.PredictionDiversity

namespace EMA

open Finset Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `ψ_t(z) = ‖z - d_{t+1}‖²/2`. -/
def psiPot (d : ℕ → W) (t : ℕ) (z : W) : ℝ := (1 / 2) * ‖z - d (t + 1)‖ ^ 2

lemma hasGradientAt_psiPot [CompleteSpace W] (d : ℕ → W) (t : ℕ) (z : W) :
    HasGradientAt (psiPot d t) (z - d (t + 1)) z := by
  have h := ((hasStrictFDerivAt_norm_sq (z - d (t + 1))).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const (d (t + 1)))).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext y; simp only [psiPot, Function.comp, id]
  · ext y; simp

/-- the perturbation specialization of (A.3) and (A.13): `d̃_{t+1} = β d̃_t + (1-β) d_{t+1}` and
`d̃_{t+1} = d̃_t - (1-β) ∇ψ_t(d̃_t)` (Mathlib gradient). -/
theorem perturbation_potential [CompleteSpace W] (β : ℝ) (w v : ℕ → W) (t : ℕ) :
    ema β w (t + 1) - ema β v (t + 1)
        = β • (ema β w t - ema β v t) + (1 - β) • (w (t + 1) - v (t + 1)) ∧
    ema β w (t + 1) - ema β v (t + 1)
        = (ema β w t - ema β v t)
          - (1 - β) • gradient (psiPot (fun s => w s - v s) t) (ema β w t - ema β v t) := by
  have h1 : ema β w (t + 1) - ema β v (t + 1)
      = β • (ema β w t - ema β v t) + (1 - β) • (w (t + 1) - v (t + 1)) := by
    rw [ema_succ, ema_succ, smul_sub, smul_sub]; abel
  refine ⟨h1, ?_⟩
  rw [(hasGradientAt_psiPot (fun s => w s - v s) t _).gradient, h1]
  module

/-- `eq:perturbation_energy`: `‖d̃_T‖² = ∑ q ‖d_t‖² - ∑ q ‖d_t - d̃_T‖²
= ∑ q ‖d_t‖² - ½ ∑_{s,t} q_s q_t ‖d_s - d_t‖² = ∑ q ‖d_t‖² - 2(1-β) ∑_{t<T} β^{T-t} ψ_t(d̃_t)`. -/
theorem perturbation_energy (β : ℝ) (d : ℕ → W) (T : ℕ) :
    ‖ema β d T‖ ^ 2 = ∑ t ∈ range (T + 1), weight β T t * ‖d t‖ ^ 2
        - ∑ t ∈ range (T + 1), weight β T t * ‖d t - ema β d T‖ ^ 2 ∧
    ‖ema β d T‖ ^ 2 = ∑ t ∈ range (T + 1), weight β T t * ‖d t‖ ^ 2
        - (1 / 2) * ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
            weight β T s * weight β T t * ‖d s - d t‖ ^ 2 ∧
    ‖ema β d T‖ ^ 2 = ∑ t ∈ range (T + 1), weight β T t * ‖d t‖ ^ 2
        - 2 * (1 - β) * ∑ t ∈ range T, β ^ (T - t) * psiPot d t (ema β d t) := by
  have hE := two_histMin_endpoint β d T
  have hM := histMin_eq β d T
  have hP := two_histMin_pairwise β d T
  have hC := histMin_closed_form β d T
  have hpsi : ∑ t ∈ range T, β ^ (T - t) * phi (ContinuousLinearMap.id ℝ W) d t (ema β d t)
      = ∑ t ∈ range T, β ^ (T - t) * psiPot d t (ema β d t) := by
    refine sum_congr rfl fun t _ => ?_
    rw [phi, quadPot_id, psiPot]
  rw [hpsi] at hC
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Weighted Cauchy–Schwarz with nonnegative weights. -/
lemma weighted_cs {ι : Type*} (s : Finset ι) (q a b : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∑ i ∈ s, q i * a i * b i ≤ √(∑ i ∈ s, q i * a i ^ 2) * √(∑ i ∈ s, q i * b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(q i) * a i) (fun i => √(q i) * b i)
  have e1 : ∑ i ∈ s, √(q i) * a i * (√(q i) * b i) = ∑ i ∈ s, q i * a i * b i :=
    sum_congr rfl fun i hi => by
      rw [show √(q i) * a i * (√(q i) * b i) = (√(q i) * √(q i)) * a i * b i by ring,
        Real.mul_self_sqrt (hq i hi)]
  have e2 : ∀ c : ι → ℝ, ∑ i ∈ s, (√(q i) * c i) ^ 2 = ∑ i ∈ s, q i * c i ^ 2 := fun c =>
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hq i hi)]
  rwa [e1, e2, e2] at h

lemma ema_mem_of_convex {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {S : Set W} (hS : Convex ℝ S)
    {w : ℕ → W} {T : ℕ} (hw : ∀ t ≤ T, w t ∈ S) : ema β w T ∈ S := by
  rw [ema_eq_weighted]
  exact hS.sum_mem (fun t _ => weight_nonneg hβ0 hβ1 T t) (weight_sum β T)
    fun t ht => hw t (Nat.lt_succ_iff.mp (mem_range.mp ht))

/-- Scalar fencing step: if `G(0) = 0` and `|G'(s)| ≤ K((1-s)a + s b)` on `[0,1)`, then
`|G(1)| ≤ K (a + b)/2`. -/
lemma fence_linear {G G' : ℝ → ℝ} {K a b : ℝ}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Icc 0 1) s) (h0 : G 0 = 0)
    (hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖G' s‖ ≤ K * ((1 - s) * a + s * b)) :
    |G 1| ≤ K * (a + b) / 2 := by
  set B : ℝ → ℝ := fun s => K * (a * s + (b - a) * s ^ 2 / 2) with hB
  have hBd : ∀ s, HasDerivAt B (K * ((1 - s) * a + s * b)) s := by
    intro s
    have h1 := ((hasDerivAt_id' s).const_mul a).fun_add
      (((hasDerivAt_pow 2 s).const_mul (b - a)).div_const 2)
    have := h1.const_mul K
    convert this using 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hGd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Ici s) s := fun s hs =>
    (hG s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hGc : ContinuousOn G (Icc 0 1) := fun s hs => (hG s hs).continuousWithinAt
  have h00 : ‖G 0‖ ≤ B 0 := by simp [hB, h0]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hGc hGd h00 hBd hb
    (right_mem_Icc.mpr zero_le_one)
  rw [Real.norm_eq_abs] at h
  calc |G 1| ≤ B 1 := h
    _ = K * (a + b) / 2 := by simp only [hB]; ring

/-- Pathwise representation-defect estimate (`eq:representation_defect_derivative` integrated
over `s ∈ [0,1]`). `S` is any convex set containing both histories on which `g = ℓ(·; z)` has
derivative `Jg` with `‖Jg a - Jg b‖ ≤ L ‖a - b‖`, `L ≥ 0` (e.g. the convex hull of the two
histories). -/
theorem representation_defect_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w v : ℕ → W) (T : ℕ)
    {g : W → ℝ} {Jg : W → W →L[ℝ] ℝ} {L : ℝ} (hL : 0 ≤ L) {S : Set W} (hS : Convex ℝ S)
    (hw : ∀ t ≤ T, w t ∈ S) (hv : ∀ t ≤ T, v t ∈ S)
    (hg : ∀ z ∈ S, HasFDerivWithinAt g (Jg z) S z)
    (hJ : ∀ a ∈ S, ∀ b ∈ S, ‖Jg a - Jg b‖ ≤ L * ‖a - b‖) :
    |(g (ema β w T) - ∑ t ∈ range (T + 1), weight β T t * g (w t))
        - (g (ema β v T) - ∑ t ∈ range (T + 1), weight β T t * g (v t))|
      ≤ L / √2 * (√(histMin β w T) + √(histMin β v T))
          * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - v t‖ ^ 2) := by
  have hq0 : ∀ t, 0 ≤ weight β T t := weight_nonneg hβ0 hβ1 T
  have hwt : ema β w T ∈ S := ema_mem_of_convex hβ0 hβ1 hS hw
  have hvt : ema β v T ∈ S := ema_mem_of_convex hβ0 hβ1 hS hv
  have hdt : ema β w T - ema β v T = ∑ t ∈ range (T + 1), weight β T t • (w t - v t) := by
    rw [ema_eq_weighted, ema_eq_weighted, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => (smul_sub _ _ _).symm
  have hmem : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hpath : ∀ {x y : W}, x ∈ S → y ∈ S → MapsTo (fun s : ℝ => y + s • (x - y)) (Icc 0 1) S :=
    fun hx hy s hs => hS.add_smul_sub_mem hy hx hs
  have hline : ∀ (x y : W) (s : ℝ), HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
    intro x y s
    have := ((hasDerivAt_id s).smul_const (x - y)).const_add y
    simpa using this
  -- the representation defect along the interpolation
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => g (ema β v T + s • (ema β w T - ema β v T))
      - ∑ t ∈ range (T + 1), weight β T t * g (v t + s • (w t - v t)) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → ℝ, F' = fun s =>
      Jg (ema β v T + s • (ema β w T - ema β v T)) (ema β w T - ema β v T)
      - ∑ t ∈ range (T + 1), weight β T t * Jg (v t + s • (w t - v t)) (w t - v t) := ⟨_, rfl⟩
  have hcomp : ∀ x y : W, x ∈ S → y ∈ S → ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => g (y + s • (x - y))) (Jg (y + s • (x - y)) (x - y))
        (Icc 0 1) s := by
    intro x y hx hy s hs
    have hm : y + s • (x - y) ∈ S := hS.add_smul_sub_mem hy hx hs
    have h := (hg (y + s • (x - y)) hm).comp_hasDerivWithinAt s (hline x y s).hasDerivWithinAt
      (hpath hx hy)
    exact h
  have hFd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' s) (Icc 0 1) s := by
    intro s hs
    have h1 := hcomp (ema β w T) (ema β v T) hwt hvt s hs
    have h2 : ∀ t ∈ range (T + 1), HasDerivWithinAt
        (fun s => weight β T t * g (v t + s • (w t - v t)))
        (weight β T t * Jg (v t + s • (w t - v t)) (w t - v t)) (Icc 0 1) s := fun t ht =>
      (hcomp (w t) (v t) (hw t (hmem t ht)) (hv t (hmem t ht)) s hs).const_mul (weight β T t)
    have h3 := h1.sub (HasDerivWithinAt.fun_sum h2)
    rw [hF, hF']
    exact h3
  -- weighted squared norms
  have hcw : ∑ t ∈ range (T + 1), weight β T t * ‖ema β w T - w t‖ ^ 2 = 2 * histMin β w T := by
    rw [histMin_eq, mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [norm_sub_rev]; ring
  have hcv : ∑ t ∈ range (T + 1), weight β T t * ‖ema β v T - v t‖ ^ 2 = 2 * histMin β v T := by
    rw [histMin_eq, mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [norm_sub_rev]; ring
  -- derivative bound
  have hsc : ∀ (c : ℝ) (x : ℕ → W), 0 ≤ c →
      √(∑ t ∈ range (T + 1), weight β T t * ‖c • x t‖ ^ 2)
        = c * √(∑ t ∈ range (T + 1), weight β T t * ‖x t‖ ^ 2) := by
    intro c x hc
    have : ∑ t ∈ range (T + 1), weight β T t * ‖c • x t‖ ^ 2
        = c ^ 2 * ∑ t ∈ range (T + 1), weight β T t * ‖x t‖ ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]; ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hF'b : ∀ s ∈ Ico (0 : ℝ) 1, ‖F' s‖ ≤
      (L * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - v t‖ ^ 2))
        * ((1 - s) * √(2 * histMin β v T) + s * √(2 * histMin β w T)) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hrep : F' s = ∑ t ∈ range (T + 1), weight β T t *
        (Jg (ema β v T + s • (ema β w T - ema β v T)) - Jg (v t + s • (w t - v t))) (w t - v t) := by
      have hlin : ∀ z, Jg z (ema β w T - ema β v T)
          = ∑ t ∈ range (T + 1), weight β T t * Jg z (w t - v t) := fun z => by
        rw [hdt, map_sum]
        exact sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
      rw [hF']
      simp only [sub_apply, mul_sub, sum_sub_distrib]
      rw [hlin]
    have hdiff : ∀ t, (ema β v T + s • (ema β w T - ema β v T)) - (v t + s • (w t - v t))
        = (1 - s) • (ema β v T - v t) + s • (ema β w T - w t) := by
      intro t; module
    have hterm : ∀ t ∈ range (T + 1), |weight β T t *
        (Jg (ema β v T + s • (ema β w T - ema β v T)) - Jg (v t + s • (w t - v t))) (w t - v t)|
        ≤ weight β T t * (L * ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖)
          * ‖w t - v t‖ := by
      intro t ht
      rw [abs_mul, abs_of_nonneg (hq0 t), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hq0 t)
      rw [← Real.norm_eq_abs, ← hdiff]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (hJ _ (hpath hwt hvt hs') _
        (hpath (hw t (hmem t ht)) (hv t (hmem t ht)) hs')) (norm_nonneg _)
    have hCS := weighted_cs (range (T + 1)) (weight β T)
      (fun t => ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖) (fun t => ‖w t - v t‖)
      (fun t _ => hq0 t)
    have hMk := weighted_minkowski (range (T + 1)) (weight β T) (fun t _ => hq0 t)
      (fun t => (1 - s) • (ema β v T - v t)) (fun t => s • (ema β w T - w t))
    rw [hsc (1 - s) (fun t => ema β v T - v t) (by linarith [hs.2]),
      hsc s (fun t => ema β w T - w t) hs.1, hcv, hcw] at hMk
    rw [hrep, Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    have e : ∑ t ∈ range (T + 1), weight β T t
          * (L * ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖) * ‖w t - v t‖
        = L * ∑ t ∈ range (T + 1), weight β T t
          * ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖ * ‖w t - v t‖ := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    rw [e]
    calc L * ∑ t ∈ range (T + 1), weight β T t
          * ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖ * ‖w t - v t‖
        ≤ L * (√(∑ t ∈ range (T + 1), weight β T t
            * ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖ ^ 2)
            * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - v t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS hL
      _ ≤ L * (((1 - s) * √(2 * histMin β v T) + s * √(2 * histMin β w T))
            * √(∑ t ∈ range (T + 1), weight β T t * ‖w t - v t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMk (Real.sqrt_nonneg _)) hL
      _ = _ := by ring
  -- fencing
  have hfence := fence_linear (G := fun s => F s - F 0) (G' := F')
    (fun s hs => (hFd s hs).sub_const (F 0)) (by simp) hF'b
  have hF0 : F 0 = g (ema β v T) - ∑ t ∈ range (T + 1), weight β T t * g (v t) := by
    rw [hF]; simp
  have hF1 : F 1 = g (ema β w T) - ∑ t ∈ range (T + 1), weight β T t * g (w t) := by
    rw [hF]; simp
  simp only [hF0, hF1] at hfence
  calc _ ≤ _ := hfence
    _ = _ := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
      have h2 : √(2 : ℝ) ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      ring

end

end EMA
