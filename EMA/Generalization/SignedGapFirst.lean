/-
`thm:explicit_signed_gap`, first-moment bound `eq:explicit_signed_gap_first`, and its inputs from
the proof of `thm:potential_stability` (`eq:history_point_radius`,
`eq:generalization_memory_first_moment`, `eq:history_radius_average`).

* `representation_defect_le_first` : step (a) of `eq:representation_defect_derivative` integrated
  over `s ∈ [0,1]` with a radius `R_t ≥ max(‖w̃_T - w_t‖, ‖w̃_{T,i} - w_{t,i}‖)`.
* `gap_diff_le_of_pathwise` : replace-one assembly `|γ̃_T - ∑_t q γ_t| ≤ N⁻¹ ∑_i E Φ_i` from a
  pathwise bound `Φ_i` on the representation-defect difference.
* `abs_diff_weight_sum` : `∑_{t,j} q_{T,t} q_{T,j} |t - j| = 2β(1-β^T)(1-β^{T+1})/(1-β²)`
  (the counting-cuts identity of `eq:history_radius_average`).
* `psgd_step_le`, `psgd_radius` : `‖w_{t+1} - w_t‖ ≤ αG`, `eq:history_point_radius` for projected
  minibatch SGD on a region of diameter `D` with constant `α`.
* `psgd_sum_diff_le` : `∑_i ‖d_{t,i}‖ ≤ 2αG ∑_{s<t} r^{t-1-s}` (any data-independent schedule).
* `explicit_signed_gap_first` : `eq:explicit_signed_gap_first`.
-/
import EMA.Generalization.ExposureExpectation
import EMA.Geometry.Kernel
import EMA.Tracking.WorstCase

namespace EMA

open MeasureTheory Finset Set
open scoped RealInnerProductSpace

noncomputable section

section Pathwise

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- First-moment version of `representation_defect_le`. -/
theorem representation_defect_le_first {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (w v : ℕ → W)
    (T : ℕ) {g : W → ℝ} {Jg : W → W →L[ℝ] ℝ} {L : ℝ} (hL : 0 ≤ L) {S : Set W}
    (hS : Convex ℝ S) (hw : ∀ t ≤ T, w t ∈ S) (hv : ∀ t ≤ T, v t ∈ S)
    (hg : ∀ z ∈ S, HasFDerivWithinAt g (Jg z) S z)
    (hJ : ∀ a ∈ S, ∀ b ∈ S, ‖Jg a - Jg b‖ ≤ L * ‖a - b‖) (R : ℕ → ℝ)
    (hRw : ∀ t ≤ T, ‖ema β w T - w t‖ ≤ R t) (hRv : ∀ t ≤ T, ‖ema β v T - v t‖ ≤ R t) :
    |(g (ema β w T) - ∑ t ∈ range (T + 1), weight β T t * g (w t))
        - (g (ema β v T) - ∑ t ∈ range (T + 1), weight β T t * g (v t))|
      ≤ L * ∑ t ∈ range (T + 1), weight β T t * R t * ‖w t - v t‖ := by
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
    exact (hg (y + s • (x - y)) hm).comp_hasDerivWithinAt s (hline x y s).hasDerivWithinAt
      (hpath hx hy)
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
  set K := L * ∑ t ∈ range (T + 1), weight β T t * R t * ‖w t - v t‖ with hK
  have hF'b : ∀ s ∈ Ico (0 : ℝ) 1, ‖F' s‖ ≤ K * ((1 - s) * 1 + s * 1) := by
    intro s hs
    rw [show (1 - s) * 1 + s * 1 = 1 by ring, mul_one]
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hrep : F' s = ∑ t ∈ range (T + 1), weight β T t *
        (Jg (ema β v T + s • (ema β w T - ema β v T)) - Jg (v t + s • (w t - v t))) (w t - v t) := by
      have hlin : ∀ z, Jg z (ema β w T - ema β v T)
          = ∑ t ∈ range (T + 1), weight β T t * Jg z (w t - v t) := fun z => by
        rw [hdt, map_sum]
        exact sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
      rw [hF']
      simp only [ContinuousLinearMap.sub_apply, mul_sub, sum_sub_distrib]
      rw [hlin]
    have hdiff : ∀ t, (ema β v T + s • (ema β w T - ema β v T)) - (v t + s • (w t - v t))
        = (1 - s) • (ema β v T - v t) + s • (ema β w T - w t) := by
      intro t; module
    have hterm : ∀ t ∈ range (T + 1), |weight β T t *
        (Jg (ema β v T + s • (ema β w T - ema β v T)) - Jg (v t + s • (w t - v t))) (w t - v t)|
        ≤ weight β T t * R t * ‖w t - v t‖ * L := by
      intro t ht
      rw [abs_mul, abs_of_nonneg (hq0 t)]
      have hrad : ‖(1 - s) • (ema β v T - v t) + s • (ema β w T - w t)‖ ≤ R t := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs.1]
        have h1 := mul_le_mul_of_nonneg_left (hRv t (hmem t ht)) (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
        have h2 := mul_le_mul_of_nonneg_left (hRw t (hmem t ht)) hs.1
        linarith
      have hop : |(Jg (ema β v T + s • (ema β w T - ema β v T)) - Jg (v t + s • (w t - v t)))
          (w t - v t)| ≤ L * R t * ‖w t - v t‖ := by
        rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (hJ _ (hpath hwt hvt hs') _ (hpath (hw t (hmem t ht)) (hv t (hmem t ht)) hs')).trans ?_
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left hrad hL
      calc weight β T t * |(Jg (ema β v T + s • (ema β w T - ema β v T))
            - Jg (v t + s • (w t - v t))) (w t - v t)|
          ≤ weight β T t * (L * R t * ‖w t - v t‖) := mul_le_mul_of_nonneg_left hop (hq0 t)
        _ = _ := by ring
    rw [hrep, Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
    rw [hK, mul_sum]; exact sum_congr rfl fun t _ => by ring
  have hfence := fence_linear (G := fun s => F s - F 0) (G' := F')
    (fun s hs => (hFd s hs).sub_const (F 0)) (by simp) hF'b
  have hF0 : F 0 = g (ema β v T) - ∑ t ∈ range (T + 1), weight β T t * g (v t) := by
    rw [hF]; simp
  have hF1 : F 1 = g (ema β w T) - ∑ t ∈ range (T + 1), weight β T t * g (w t) := by
    rw [hF]; simp
  simp only [hF0, hF1] at hfence
  calc _ ≤ _ := hfence
    _ = _ := by ring

end Pathwise

/-! ### Replace-one assembly from a pathwise bound -/

section Assembly

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N : ℕ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `|γ̃_T - ∑_t q_{T,t} γ_t| ≤ N⁻¹ ∑_i E Φ_i` whenever `Φ_i` bounds the difference of the
representation defects of the two coupled runs pathwise. -/
lemma gap_diff_le_of_pathwise [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] (β : ℕ → ℝ)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hFt : ∀ t ≤ T, Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (traj p.1.1 p.1.2 t) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFti : ∀ t ≤ T, ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (traj p.1 p.2 t) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (Φ : Fin N → Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ) (hΦ : ∀ i, Integrable (Φ i) (coupled Q P N))
    (hpt : ∀ i ω, |(ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)
        - ∑ t ∈ range (T + 1), weight β T t * ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i))
        - (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
        - ∑ t ∈ range (T + 1), weight β T t * ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i))| ≤ Φ i ω) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (traj ω.1 ω.2.1 t)
        - empRisk ℓ ω.2.1 (traj ω.1 ω.2.1 t)) ∂(coupled Q P N)|
      ≤ (N : ℝ)⁻¹ * ∑ i, ∫ ω, Φ i ω ∂(coupled Q P N) := by
  set ν := coupled Q P N with hν
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hmem : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [replace_one_coupled Q P (fun θ S => ema β (traj θ S) T) ℓ hF hFi]
  have hrt : ∀ t ∈ range (T + 1), ∫ ω, (popRisk P ℓ (traj ω.1 ω.2.1 t)
      - empRisk ℓ ω.2.1 (traj ω.1 ω.2.1 t)) ∂ν
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i)
          - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i)) ∂ν := fun t ht =>
    replace_one_coupled Q P (fun θ S => traj θ S t) ℓ (hFt t (hmem t ht)) (hFti t (hmem t ht))
  have hsum_t : ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (traj ω.1 ω.2.1 t)
      - empRisk ℓ ω.2.1 (traj ω.1 ω.2.1 t)) ∂ν
      = ∑ t ∈ range (T + 1), weight β T t * ((N : ℝ)⁻¹ * ∑ i, ∫ ω,
        (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i) - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i)) ∂ν) :=
    sum_congr rfl fun t ht => by rw [hrt t ht]
  rw [hsum_t]
  have hIe := fun i => replace_terms_integrable Q P (fun θ S => ema β (traj θ S) T) ℓ hF hFi i
  have hIt := fun t (ht : t ≤ T) i =>
    replace_terms_integrable Q P (fun θ S => traj θ S t) ℓ (hFt t ht) (hFti t ht) i
  set G : Fin N → (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) → ℝ := fun i ω =>
    (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i) - ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i))
      - ∑ t ∈ range (T + 1), weight β T t
        * (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i) - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i)) with hG
  have hTi : ∀ i, ∀ t ∈ range (T + 1), Integrable (fun ω => weight β T t
      * (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i) - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i))) ν :=
    fun i t ht => (((hIt t (hmem t ht) i).1).sub ((hIt t (hmem t ht) i).2)).const_mul _
  have hsumI : ∀ i, Integrable (fun ω => ∑ t ∈ range (T + 1), weight β T t
      * (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i) - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i))) ν :=
    fun i => integrable_finsetSum _ (hTi i)
  have hGint : ∀ i, ∫ ω, G i ω ∂ν
      = ∫ ω, (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
          - ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)) ∂ν
        - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i)
          - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i)) ∂ν := by
    intro i
    have hD : Integrable (fun ω => ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
        - ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)) ν := (hIe i).1.sub (hIe i).2
    simp only [hG]
    rw [integral_sub hD (hsumI i), integral_finsetSum _ (hTi i)]
    simp_rw [integral_const_mul]
  have hrewrite : (N : ℝ)⁻¹ * ∑ i, ∫ ω, (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
        - ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)) ∂ν
      - ∑ t ∈ range (T + 1), weight β T t * ((N : ℝ)⁻¹ * ∑ i, ∫ ω,
        (ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i) - ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i)) ∂ν)
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, G i ω ∂ν := by
    rw [Finset.sum_congr rfl fun i _ => hGint i, sum_sub_distrib, mul_sub]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
  rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => abs_nonneg _) (hΦ i) (Filter.Eventually.of_forall
      fun ω => ?_))
  have hGe : G i ω = -((ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)
      - ∑ t ∈ range (T + 1), weight β T t * ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i))
      - (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
      - ∑ t ∈ range (T + 1), weight β T t * ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i))) := by
    simp only [hG, mul_sub, sum_sub_distrib]; ring
  simp only
  rw [hGe, abs_neg]
  exact hpt i ω

end Assembly

/-! ### The counting-cuts identity -/

lemma sum_range_succ_sq (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range (n + 1), ∑ j ∈ range (n + 1), f t j
      = ∑ t ∈ range n, ∑ j ∈ range n, f t j + ∑ t ∈ range n, f t n
        + ∑ j ∈ range n, f n j + f n n := by
  rw [sum_range_succ, sum_congr rfl fun t _ => sum_range_succ (f t) n, sum_add_distrib,
    sum_range_succ]
  ring

/-- `eq:history_radius_average`: `∑_{t,j ≤ T} q_{T,t} q_{T,j} |t - j| = 2 tr(K_T)`. -/
theorem abs_diff_weight_sum (β : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1), weight β T t * weight β T j * |(t : ℝ) - j|
      = 2 * ∑ k ∈ range T, histKernel β T k k := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ_sq]
    have hw : ∀ t ∈ range (T + 1), weight β (T + 1) t = β T * weight β T t := fun t ht =>
      weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))
    have e1 : ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1),
        weight β (T + 1) t * weight β (T + 1) j * |(t : ℝ) - j|
        = β T ^ 2 * (2 * ∑ k ∈ range T, histKernel β T k k) := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [hw t ht, hw j hj]; ring
    have hage : ∑ t ∈ range (T + 1), weight β T t * ((T + 1 : ℕ) - (t : ℝ))
        = meanAge β T + 1 := by
      have hm := memory_age β T
      have hs := weight_sum β T
      have hcast : ∑ t ∈ range (T + 1), weight β T t * ((T : ℝ) - t) = meanAge β T := by
        rw [← hm]
        refine sum_congr rfl fun t ht => ?_
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp ht))]
      have : ∑ t ∈ range (T + 1), weight β T t * ((T + 1 : ℕ) - (t : ℝ))
          = ∑ t ∈ range (T + 1), weight β T t * ((T : ℝ) - t) + ∑ t ∈ range (T + 1), weight β T t := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_; push_cast; ring
      rw [this, hcast, hs]
    have e2 : ∑ t ∈ range (T + 1), weight β (T + 1) t * weight β (T + 1) (T + 1)
        * |(t : ℝ) - (T + 1 : ℕ)| = β T * (1 - β T) * (meanAge β T + 1) := by
      rw [← hage, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have htT : (t : ℝ) ≤ (T + 1 : ℕ) := by
        have := mem_range.mp ht; exact_mod_cast (by omega : t ≤ T + 1)
      rw [hw t ht, weight_succ_self, abs_of_nonpos (by linarith)]; ring
    have e3 : ∑ j ∈ range (T + 1), weight β (T + 1) (T + 1) * weight β (T + 1) j
        * |((T + 1 : ℕ) : ℝ) - j| = β T * (1 - β T) * (meanAge β T + 1) := by
      rw [← hage, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjT : (j : ℝ) ≤ (T + 1 : ℕ) := by
        have := mem_range.mp hj; exact_mod_cast (by omega : j ≤ T + 1)
      rw [hw j hj, weight_succ_self, abs_of_nonneg (by linarith)]; ring
    rw [e1, e2, e3]
    simp only [sub_self, abs_zero, mul_zero, add_zero]
    rw [sum_range_succ, histKernel, min_self, max_self, retProd_step]
    have hage_eq : meanAge β T = ∑ k ∈ range T, retProd β k T := by
      unfold meanAge
      refine Finset.sum_bij (fun k _ => T - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨T - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have hcomb : β T ^ 2 * (2 * ∑ k ∈ range T, histKernel β T k k)
        + 2 * (β T * (1 - β T) * ∑ k ∈ range T, retProd β k T)
        = 2 * ∑ k ∈ range T, histKernel β (T + 1) k k := by
      calc β T ^ 2 * (2 * ∑ k ∈ range T, histKernel β T k k)
            + 2 * (β T * (1 - β T) * ∑ k ∈ range T, retProd β k T)
          = 2 * (∑ k ∈ range T, β T ^ 2 * histKernel β T k k
              + ∑ k ∈ range T, β T * (1 - β T) * retProd β k T) := by
            rw [← mul_sum, ← mul_sum]; ring
        _ = 2 * ∑ k ∈ range T, (β T ^ 2 * histKernel β T k k + β T * (1 - β T) * retProd β k T) := by
            rw [← sum_add_distrib]
        _ = 2 * ∑ k ∈ range T, histKernel β (T + 1) k k := by
            congr 1; refine sum_congr rfl fun k hk => ?_
            have hkT : k ≤ T := (mem_range.mp hk).le
            simp only [histKernel, min_self, max_self, retProd_succ_right β hkT]; ring
    rw [hage_eq]
    linarith

/-! ### Projected SGD: radius and averaged pair differences -/

section PSGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {𝒵 : Type*} {N b : ℕ} {W : Set E}

lemma norm_batchGrad_le {grad : E → 𝒵 → E} {G : ℝ} (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hb : 0 < b) (S : Fin N → 𝒵) (J : Fin b → Fin N) {w : E} (hw : w ∈ W) :
    ‖batchGrad grad S J w‖ ≤ G := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [batchGrad, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hbr]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖grad w (S (J l))‖ ≤ ∑ _l : Fin b, G := sum_le_sum fun l _ => hG _ w hw
    _ = b * G := by simp

lemma psgd_step_le (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G α : ℝ} (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) (hb : 0 < b)
    (hα : 0 ≤ α) {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S : Fin N → 𝒵) (t : ℕ) :
    ‖psgd W grad α w₀ J S (t + 1) - psgd W grad α w₀ J S t‖ ≤ α * G := by
  have hw := psgd_mem (grad := grad) (α := α) hne hcl hcv hw₀ J S t
  simp only [psgd]
  conv_lhs => rw [show psgd W grad α w₀ J S t = metricProj W (psgd W grad α w₀ J S t) from
    (metricProj_of_mem hne hcl hcv hw).symm]
  refine (norm_metricProj_sub_le hne hcl hcv _ _).trans ?_
  rw [metricProj_of_mem hne hcl hcv hw, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (norm_batchGrad_le hG hb S (J t) hw) hα

/-- `eq:history_point_radius` for projected minibatch SGD with constant learning rate on a
region of diameter `D`: `‖w̃_T - w_t‖ ≤ ∑_j q_{T,j} min{D, αG|t - j|}`. -/
theorem psgd_radius (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G α D : ℝ} {β : ℕ → ℝ} (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) (hb : 0 < b)
    (hα : 0 ≤ α) (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S : Fin N → 𝒵) (T t : ℕ) :
    ‖ema β (psgd W grad α w₀ J S) T - psgd W grad α w₀ J S t‖
      ≤ ∑ j ∈ range (T + 1), weight β T j * min D (α * G * |(t : ℝ) - j|) := by
  set w := psgd W grad α w₀ J S
  have hmemW : ∀ t, w t ∈ W := psgd_mem hne hcl hcv hw₀ J S
  have hstep : ∀ s, ‖w (s + 1) - w s‖ ≤ α * G := psgd_step_le hne hcl hcv hG hb hα hw₀ J S
  have hpair : ∀ j, ‖w j - w t‖ ≤ min D (α * G * |(t : ℝ) - j|) := by
    intro j
    refine le_min (hD _ (hmemW j) _ (hmemW t)) ?_
    rcases le_total j t with hjt | htj
    · have := norm_sub_le_of_steps w hstep hjt
      rw [abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr (by exact_mod_cast hjt : (j : ℝ) ≤ t)))]
      exact this
    · have := norm_sub_le_of_steps w hstep htj
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (by exact_mod_cast
        (sub_nonneg.mpr (by exact_mod_cast htj : (t : ℝ) ≤ j)))]
      exact this
  have e : ema β w T - w t = ∑ j ∈ range (T + 1), weight β T j • (w j - w t) := by
    rw [ema_eq_weighted]
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, weight_sum, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hβ0 hβ1 T j)]
  exact mul_le_mul_of_nonneg_left (hpair j) (weight_nonneg hβ0 hβ1 T j)

/-- Averaged pair differences: `∑_i ‖d_{t,i}‖ ≤ 2αG ∑_{s<t} r^{t-1-s}` (pathwise, for every
data-independent schedule). -/
theorem psgd_sum_diff_le (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G L lam α : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLip : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S Z' : Fin N → 𝒵) (t : ℕ) :
    ∑ i, ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i (Z' i)) t‖
      ≤ 2 * α * G * ∑ k ∈ range t, (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ k := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2)
  have hG0 : 0 ≤ G := by
    obtain ⟨w, hw⟩ := hne
    rcases isEmpty_or_nonempty (Fin N) with h | ⟨⟨i⟩⟩
    · exact (norm_nonneg _).trans (hG (S (J 0 ⟨0, hb⟩)) w hw)
    · exact (norm_nonneg _).trans (hG (S i) w hw)
  have hone : ∀ i, ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i (Z' i)) t‖
      ≤ ∑ s ∈ range t, 2 * α * G / b * drawCount (J s) i * r ^ (t - 1 - s) := by
    intro i
    have h := scalar_response
      (fun t => ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i (Z' i)) t‖)
      (fun s => 2 * α * G / b * drawCount (J s) i) (fun _ => r) (fun _ => Real.sqrt_nonneg _)
      (by simp [psgd]) (fun s => psgd_pair_recursion hne hcl hcv hb hα hG hLip hmono hw₀ J S i
        (Z' i) s) t
    refine h.trans (le_of_eq (sum_congr rfl fun s _ => ?_))
    rw [prod_const, Nat.card_Ioo, Nat.sub_right_comm]
  refine (sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  rw [sum_comm]
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hs : ∀ s, ∑ i, 2 * α * G / b * drawCount (J s) i * r ^ (t - 1 - s)
      = 2 * α * G * r ^ (t - 1 - s) := by
    intro s
    rw [← sum_mul, ← mul_sum, sum_drawCount]
    field_simp
  rw [sum_congr rfl fun s _ => hs s, ← mul_sum]
  rw [sum_range_reflect (fun k => r ^ k) t]

end PSGD

/-! ### `eq:explicit_signed_gap_first` -/

section Final

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma sqrt_contraction_lt_one {α lam L : ℝ} (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) : √(1 - 2 * α * lam + α ^ 2 * L ^ 2) < 1 := by
  have hL : 0 < L := hlam.trans_le hlamL
  have h1 : α * L ^ 2 ≤ lam := by rwa [le_div_iff₀ (by positivity)] at hαL
  rw [Real.sqrt_lt' one_pos]
  nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]

/-- **`thm:explicit_signed_gap`, first-moment bound `eq:explicit_signed_gap_first`**:
`|γ̃_T - ∑_t q_{T,t} γ_t| ≤ 2LαG/(N(1-r)) · min{D, 2αGβ(1-β^T)(1-β^{T+1})/(1-β²)}`.

Hypotheses (the projected minibatch SGD conditions of `thm:explicit_sample_memory` with a region
of diameter `D`): `W` closed, convex, nonempty with `‖x - y‖ ≤ D` on `W`; data-independent seed
fixing the initialization `w₀ θ ∈ W` and the schedule (any data-independent schedule, in
particular independent uniform sampling with replacement); per-sample gradients with
`‖∇ℓ‖ ≤ G`, `L`-Lipschitz and `λ`-strongly monotone on `W`, `0 < λ ≤ L`, `0 < α ≤ λ/L²`, and
`∇ℓ(·;z)` is the gradient of `ℓ(·;z)` within `W`; `0 ≤ ℓ ≤ B` on `W`; measurability; `0 < β < 1`;
`N ≥ 1`. `r = (1 - 2αλ + α²L²)^{1/2}`. -/
theorem explicit_signed_gap_first [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α D : ℝ} {β : ℕ → ℝ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hderiv : ∀ z, ∀ x ∈ W, HasFDerivWithinAt (fun w => ℓ w z) (innerSL ℝ (grad x z)) W x)
    (T : ℕ) :
    |∫ ω, (popRisk P ℓ (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)
        - empRisk ℓ ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)) ∂(coupled Q P N)|
      ≤ 2 * L * α * G / (N * (1 - √(1 - 2 * α * lam + α ^ 2 * L ^ 2)))
          * min D (2 * α * G * ∑ k ∈ range T, histKernel β T k k) := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  set traj : Θ → (Fin N → 𝒵) → ℕ → E := fun θ S => psgd W grad α (w₀ θ) (sched θ) S with htraj
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr1 : r < 1 := sqrt_contraction_lt_one hlam hlamL hα hαL
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hL : 0 ≤ L := hlam.le.trans hlamL
  have hD0 : 0 ≤ D := by obtain ⟨x, hx⟩ := hne; simpa using hD x hx x hx
  have hG0 : 0 ≤ G := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨z⟩ : Nonempty 𝒵 := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    exact (norm_nonneg _).trans (hG z w hw)
  have hq : ∀ t, 0 ≤ weight β T t := weight_nonneg (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) T
  have hmemW : ∀ θ S t, traj θ S t ∈ W := fun θ S t => psgd_mem hne hcl hcv (hw₀ θ) _ S t
  have hK : ∀ θ S, ema β (traj θ S) T ∈ W := fun θ S =>
    ema_mem_of_convex (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) hcv fun t _ => hmemW θ S t
  have hmt : ∀ t, Measurable fun p : Θ × (Fin N → 𝒵) => traj p.1 p.2 t :=
    measurable_psgd hne hcl hcv hgradm α hw₀m hsched
  have hmT : Measurable fun p : Θ × (Fin N → 𝒵) => ema β (traj p.1 p.2) T := by
    simp_rw [ema_eq_weighted]
    exact Finset.measurable_sum _ fun t _ => (hmt t).const_smul _
  have hbd : ∀ z, ∀ w ∈ W, ‖ℓ w z‖ ≤ B := fun z w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓB z w hw).1]; exact (hℓB z w hw).2
  have hgen : ∀ {f : Θ × (Fin N → 𝒵) → E}, Measurable f → (∀ p, f p ∈ W) →
      Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (f p.1) p.2)
        ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P) ∧
      ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (f p) (p.2 i))
        (Q.prod (Measure.pi fun _ : Fin N => P)) := fun {f} hf hfW =>
    ⟨Integrable.of_bound (hℓm.comp ((hf.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hbd _ _ (hfW _)),
     fun i => Integrable.of_bound (hℓm.comp (hf.prodMk ((measurable_pi_apply i).comp
      measurable_snd))).aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hbd _ _ (hfW _))⟩
  have hFe := hgen hmT fun p => hK p.1 p.2
  have hFt := fun t => hgen (hmt t) fun p => hmemW p.1 p.2 t
  have hrep : ∀ i : Fin N, Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      (ω.1, replaced i ω) := fun i =>
    measurable_fst.prodMk (measurable_update'.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  -- the radius and the pathwise bound
  set R : ℕ → ℝ := fun t => ∑ j ∈ range (T + 1), weight β T j * min D (α * G * |(t : ℝ) - j|)
    with hR
  have hR0 : ∀ t, 0 ≤ R t := fun t => sum_nonneg fun j _ =>
    mul_nonneg (hq j) (le_min hD0 (by positivity))
  set Φ : Fin N → Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ := fun i ω =>
    L * ∑ t ∈ range (T + 1), weight β T t * R t * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖
    with hΦ
  have hΦint : ∀ i, Integrable (Φ i) (coupled Q P N) := by
    intro i
    have hm : Measurable (Φ i) := by
      refine Measurable.const_mul (Finset.measurable_sum _ fun t _ => ?_) L
      exact (((hmt t).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        ((hmt t).comp (hrep i))).norm.const_mul _
    refine Integrable.of_bound hm.aestronglyMeasurable
      (L * ∑ t ∈ range (T + 1), weight β T t * R t * D) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (hq t) (hR0 t)) (norm_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (hD _ (hmemW _ _ _) _ (hmemW _ _ _)) (mul_nonneg (hq t) (hR0 t))) hL
  have hpt : ∀ i ω, |(ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)
      - ∑ t ∈ range (T + 1), weight β T t * ℓ (traj ω.1 ω.2.1 t) (ω.2.1 i))
      - (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
      - ∑ t ∈ range (T + 1), weight β T t * ℓ (traj ω.1 (replaced i ω) t) (ω.2.1 i))|
        ≤ Φ i ω := by
    intro i ω
    have hJ : ∀ a ∈ W, ∀ c ∈ W, ‖innerSL ℝ (grad a (ω.2.1 i)) - innerSL ℝ (grad c (ω.2.1 i))‖
        ≤ L * ‖a - c‖ := fun a ha c hc => by
      rw [← map_sub, innerSL_apply_norm]; exact hLipg _ a ha c hc
    exact representation_defect_le_first (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω))
      T hL hcv (fun t _ => hmemW _ _ t) (fun t _ => hmemW _ _ t) (hderiv (ω.2.1 i)) hJ R
      (fun t _ => psgd_radius hne hcl hcv hG hb hα.le (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) hD (hw₀ ω.1) _ _ T t)
      (fun t _ => psgd_radius hne hcl hcv hG hb hα.le (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) hD (hw₀ ω.1) _ _ T t)
  have hmain := gap_diff_le_of_pathwise Q P β traj ℓ T hFe.1 hFe.2 (fun t _ => (hFt t).1)
    (fun t _ => (hFt t).2) Φ hΦint hpt
  refine hmain.trans ?_
  -- integrate the pathwise bound
  have hgeom : ∀ t, ∑ k ∈ range t, r ^ k ≤ 1 / (1 - r) := by
    intro t
    rw [geom_sum_eq hr1.ne]
    rw [show (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 t]) (by linarith)
  have hpt2 : ∀ ω, ∑ i, Φ i ω ≤ L * (2 * α * G / (1 - r)) * ∑ t ∈ range (T + 1), weight β T t * R t := by
    intro ω
    simp only [hΦ]
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sum]
    have hs := psgd_sum_diff_le hne hcl hcv hb hα.le hG hLipg hmono (hw₀ ω.1) (sched ω.1) ω.2.1
      ω.2.2 t
    calc weight β T t * R t * ∑ i, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖
        ≤ weight β T t * R t * (2 * α * G * (1 / (1 - r))) :=
          mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (hgeom t)
            (by positivity))) (mul_nonneg (hq t) (hR0 t))
      _ = _ := by ring
  have hint : ∫ ω, ∑ i, Φ i ω ∂(coupled Q P N)
      ≤ L * (2 * α * G / (1 - r)) * ∑ t ∈ range (T + 1), weight β T t * R t := by
    have := integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sum_nonneg fun i _ =>
        mul_nonneg hL (sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hq t) (hR0 t))
          (norm_nonneg _)))
      (integrable_const (L * (2 * α * G / (1 - r)) * ∑ t ∈ range (T + 1), weight β T t * R t)
        (μ := coupled Q P N)) (Filter.Eventually.of_forall hpt2)
    rwa [integral_const, probReal_univ, one_smul] at this
  -- the radius average
  have hRsum : ∑ t ∈ range (T + 1), weight β T t * R t
      ≤ min D (2 * α * G * ∑ k ∈ range T, histKernel β T k k) := by
    have hexp : ∑ t ∈ range (T + 1), weight β T t * R t = ∑ t ∈ range (T + 1),
        ∑ j ∈ range (T + 1), weight β T t * weight β T j * min D (α * G * |(t : ℝ) - j|) := by
      refine sum_congr rfl fun t _ => ?_
      rw [hR, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hexp]
    refine le_min ?_ ?_
    · calc _ ≤ ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1), weight β T t * weight β T j * D :=
            sum_le_sum fun t _ => sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hq t) (hq j))
        _ = D := by
            have h : ∀ t, ∑ j ∈ range (T + 1), weight β T t * weight β T j * D
                = weight β T t * D := by
              intro t; rw [← sum_mul, ← mul_sum, weight_sum, mul_one]
            rw [sum_congr rfl fun t _ => h t, ← sum_mul, weight_sum, one_mul]
    · calc _ ≤ ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1),
              weight β T t * weight β T j * (α * G * |(t : ℝ) - j|) :=
            sum_le_sum fun t _ => sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (hq t) (hq j))
        _ = α * G * ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1),
              weight β T t * weight β T j * |(t : ℝ) - j| := by
            rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [abs_diff_weight_sum β T]; ring
  rw [← integral_finsetSum _ fun i _ => hΦint i]
  have h1r : 0 < 1 - r := by linarith
  calc (N : ℝ)⁻¹ * ∫ ω, ∑ i, Φ i ω ∂(coupled Q P N)
      ≤ (N : ℝ)⁻¹ * (L * (2 * α * G / (1 - r)) * ∑ t ∈ range (T + 1), weight β T t * R t) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hN.le)
    _ ≤ (N : ℝ)⁻¹ * (L * (2 * α * G / (1 - r))
          * min D (2 * α * G * ∑ k ∈ range T, histKernel β T k k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRsum (by positivity))
          (inv_nonneg.mpr hN.le)
    _ = _ := by field_simp

end Final

end

end EMA
