/-
Pathwise identities for `Σ_T` (appendices B–C) under a general deterministic schedule
`β : ℕ → ℝ`:

* `geometry_work` : `eq:geometry_work` (operator identity, every `T₀ ≤ T`).
* `dispersion_energy` : trace of `eq:geometry_work` at `T₀ = 0`.
* `range_histCov` : `range Σ_T = span{u_0, …, u_{T-1}}` (`β_t ∈ (0, 1)`, `α_t ≠ 0`).
* `histCov_tendsto_zero_iff` : `Σ_T → 0 ⇔ α_t u_t → 0` under uniform bounds `0 < βmin ≤ β_t ≤ βmax < 1`.
* `geometry_aligned_attained` : aligned updates `u_t = G e` attain `eq:geometry_aligned_bound`.
-/
import EMA.Geometry.Dispersion
import EMA.Geometry.KernelFactors

namespace EMA

open Finset Filter Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The work operator `α_t(e_t u_tᵀ + u_t e_tᵀ) + α_t² u_t u_tᵀ` of `eq:geometry_work`. -/
def workOp (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) : E →L[ℝ] E :=
  α t • (InnerProductSpace.rankOne ℝ (lag β (online w₀ α u) t) (u t)
      + InnerProductSpace.rankOne ℝ (u t) (lag β (online w₀ α u) t))
    + (α t ^ 2) • outer (u t)

lemma inner_workOp_apply (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) (v : E) :
    inner ℝ v (workOp β w₀ α u t v)
      = 2 * α t * inner ℝ v (lag β (online w₀ α u) t) * inner ℝ v (u t)
        + α t ^ 2 * inner ℝ v (u t) ^ 2 := by
  simp only [workOp, _root_.add_apply, _root_.smul_apply,
    InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right, inner_outer_self]
  rw [real_inner_comm (u t) v, real_inner_comm (lag β (online w₀ α u) t) v]
  ring

lemma isSymm_workOp (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    IsSymm (workOp β w₀ α u t) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, workOp, _root_.add_apply,
    _root_.smul_apply, InnerProductSpace.rankOne_apply, outer_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring_nf
  simp only [real_inner_comm]
  ring

/-- `vᵀ Σ_T v = 2 Q_T(w̃_T; v vᵀ)`. -/
lemma inner_histCov_eq_histPot (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (histCov β w T v) = 2 * histPot β (outer v) w T (ema β w T) := by
  rw [inner_histCov_apply, histPot, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [quadPot_comm, quadPot, inner_outer_self, real_inner_comm]; ring

/-- **`eq:geometry_work`**: for every `T₀ ≤ T` and any schedule `β : ℕ → ℝ`,
`Σ_T = β_{T₀:T}(Σ_{T₀} + (1 - β_{T₀:T}) e_{T₀} e_{T₀}ᵀ)
  + ∑_{t=T₀}^{T-1} β_{t:T}(1 - β_{t:T}) [α_t(e_t u_tᵀ + u_t e_tᵀ) + α_t² u_t u_tᵀ]`. -/
theorem geometry_work (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    histCov β (online w₀ α u) T
      = retProd β T₀ T • (histCov β (online w₀ α u) T₀
          + (1 - retProd β T₀ T) • outer (lag β (online w₀ α u) T₀))
        + ∑ t ∈ Ico T₀ T, (retProd β t T * (1 - retProd β t T)) • workOp β w₀ α u t := by
  set w := online w₀ α u with hw
  have hR : IsSymm (retProd β T₀ T • (histCov β w T₀ + (1 - retProd β T₀ T) • outer (lag β w T₀))
      + ∑ t ∈ Ico T₀ T, (retProd β t T * (1 - retProd β t T)) • workOp β w₀ α u t) :=
    isSymm_add (isSymm_smul _ (isSymm_add (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_outer _))))
      (isSymm_sum _ _ fun t _ => isSymm_smul _ (isSymm_workOp _ _ _ _ _))
  have hS := isSymm_sub (isSymm_histCov β w T) hR
  have h0 := (LinearMap.IsSymmetric.inner_map_self_eq_zero hS).mp (by
    intro v
    simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, inner_sub_left]
    rw [sub_eq_zero, real_inner_comm v (histCov β w T v)]
    conv_rhs => rw [real_inner_comm]
    rw [inner_histCov_eq_histPot, energy_dispersion β (isSymm_outer v) w hT]
    have hq : quadPot (outer v) (w T₀) (ema β w T₀) = (1 / 2) * inner ℝ v (lag β w T₀) ^ 2 := by
      rw [quadPot, inner_outer_self, real_inner_comm]; rfl
    have hc : ∀ t, phi (outer v) w t (ema β w t) - quadPot (outer v) (w t) (ema β w t)
        = α t * inner ℝ v (lag β w t) * inner ℝ v (u t) + α t ^ 2 / 2 * inner ℝ v (u t) ^ 2 := by
      intro t
      have h := potential_work (isSymm_outer v) β w₀ α u t
      rw [centerWork, ← hw] at h
      rw [h]
      simp only [outer_apply, inner_smul_right, real_inner_comm v]
      ring
    rw [hq]
    simp_rw [hc]
    simp only [_root_.add_apply, _root_.smul_apply, sum_apply, inner_add_right,
      inner_smul_right, inner_sum, inner_workOp_apply, inner_histCov_eq_histPot, inner_outer_self]
    rw [mul_add, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun t _ => ?_
      ring)
  rw [← sub_eq_zero]
  exact ContinuousLinearMap.coe_injective (by simpa using h0)

/-- Trace of `eq:geometry_work` at `T₀ = 0`:
`tr Σ_T = ∑_{t<T} β_{t:T}(1 - β_{t:T}) (2 α_t ⟪e_t, u_t⟫ + α_t² ‖u_t‖²)`. -/
theorem dispersion_energy [FiniteDimensional ℝ E] (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (T : ℕ) :
    LinearMap.trace ℝ E (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
      = ∑ t ∈ range T, retProd β t T * (1 - retProd β t T)
          * (2 * α t * inner ℝ (lag β (online w₀ α u) t) (u t) + α t ^ 2 * ‖u t‖ ^ 2) := by
  rw [trace_histCov, histMin,
    energy_dispersion β (isSymmetric_id (E := E)) (online w₀ α u) (Nat.zero_le T)]
  simp only [histPot, zero_add, range_one, sum_singleton, weight_zero_right,
    ema_zero, quadPot_self, mul_zero, add_zero, zero_add, Nat.Ico_zero_eq_range]
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hc := potential_work (isSymmetric_id (E := E)) β w₀ α u t
  rw [centerWork] at hc
  rw [hc]
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  ring

/-- `range Σ_T = span{u_0, …, u_{T-1}}` for `β_t ∈ (0, 1)` and `α_t ≠ 0` (`t < T`). -/
theorem range_histCov [FiniteDimensional ℝ E] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) (w₀ : E) {α : ℕ → ℝ} (u : ℕ → E) (T : ℕ) (hα : ∀ t < T, α t ≠ 0) :
    LinearMap.range (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
      = Submodule.span ℝ (u '' Set.Iio T) := by
  set R := LinearMap.range (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, geometry_kernel (fun t => (hβ0 t).ne')]
    simp only [kernelOp, sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply]
    refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j _ => ?_
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨i, Set.mem_Iio.mpr (mem_range.mp hi), rfl⟩
  · rw [← Submodule.orthogonal_orthogonal R, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have h0 : inner ℝ v (histCov β (online w₀ α u) T v) = 0 := by
      rw [real_inner_comm]; exact hv _ ⟨v, rfl⟩
    rw [inner_histCov_kernel (fun t => (hβ0 t).ne')] at h0
    have hk := (kernel_posDef hβ0 hβ1 (fun i => α i * inner ℝ v (u i)) T).2
      (by rw [← h0]) i (Set.mem_Iio.mp hi)
    exact (mul_eq_zero.mp hk).resolve_left (hα i (Set.mem_Iio.mp hi))

/-- A nonnegative sequence with `a_{n+1} ≤ c a_n + b_n`, `0 ≤ c < 1`, `b_n → 0` tends to `0`. -/
lemma tendsto_zero_of_contraction {a b : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : ∀ n, 0 ≤ a n) (hrec : ∀ n, a (n + 1) ≤ c * a n + b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε * (1 - c) / 2 := by
    have : 0 < 1 - c := by linarith
    positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hb _ hε'
  have hbnd : ∀ k, a (N₀ + k) ≤ c ^ k * a N₀ + ε / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hb' : b (N₀ + k) < ε * (1 - c) / 2 := by
        have := hN₀ (N₀ + k) (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      calc a (N₀ + (k + 1)) = a (N₀ + k + 1) := by rw [add_assoc]
        _ ≤ c * a (N₀ + k) + b (N₀ + k) := hrec _
        _ ≤ c * (c ^ k * a N₀ + ε / 2) + ε * (1 - c) / 2 := by
            have := mul_le_mul_of_nonneg_left ih hc0
            linarith
        _ = c ^ (k + 1) * a N₀ + ε / 2 := by ring
  have hpow : Tendsto (fun k => c ^ k * a N₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (a N₀)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow _ (half_pos hε)
  refine ⟨N₀ + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N₀ + k := ⟨n - N₀, by omega⟩
  have h1 := hK k (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc0 _) (ha N₀))] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha _)]
  linarith [hbnd k]

lemma norm_outer_le (x : E) : ‖outer x‖ ≤ ‖x‖ ^ 2 := by
  unfold outer; rw [InnerProductSpace.norm_rankOne, sq]

/-- `‖e_T‖² ≤ (β_{T-1} / (1 - β_{T-1})) ‖Σ_T‖` for `T ≥ 1` (from `eq:geometry_terminal`). -/
lemma lag_sq_le_norm_histCov {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (w : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    ‖lag β w T‖ ^ 2 ≤ β (T - 1) / (1 - β (T - 1)) * ‖histCov β w T‖ := by
  set l := lag β w T
  have h := (loewner_le_iff (isSymm_outer _) (isSymm_smul _ (isSymm_histCov _ _ _))).mp
    (geometry_terminal hβ0 hβ1 w hT) l
  rw [inner_outer_self, _root_.smul_apply, inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hc : 0 ≤ β (T - 1) / (1 - β (T - 1)) :=
    div_nonneg (hβ0 _).le (sub_nonneg.mpr (hβ1 _).le)
  have h2 : inner ℝ l (histCov β w T l) ≤ ‖histCov β w T‖ * ‖l‖ ^ 2 := by
    calc inner ℝ l (histCov β w T l) ≤ ‖l‖ * ‖histCov β w T l‖ := real_inner_le_norm _ _
      _ ≤ ‖l‖ * (‖histCov β w T‖ * ‖l‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖histCov β w T‖ * ‖l‖ ^ 2 := by ring
  have h3 : (‖l‖ ^ 2) ^ 2 ≤ (β (T - 1) / (1 - β (T - 1)) * ‖histCov β w T‖) * ‖l‖ ^ 2 := by
    calc (‖l‖ ^ 2) ^ 2 ≤ β (T - 1) / (1 - β (T - 1)) * inner ℝ l (histCov β w T l) := h
      _ ≤ β (T - 1) / (1 - β (T - 1)) * (‖histCov β w T‖ * ‖l‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by ring
  rcases (sq_nonneg ‖l‖).lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; exact mul_nonneg hc (norm_nonneg _)

/-- B.1, consequence of (B.8): under uniform retention bounds, the lag tends
 to zero if and only if the actual parameter increments tend to zero. -/
theorem lag_tendsto_zero_iff {β : ℕ → ℝ} {βmin βmax : ℝ} (hmin : 0 < βmin) (hmax : βmax < 1)
    (hlo : ∀ t, βmin ≤ β t) (hhi : ∀ t, β t ≤ βmax) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) :
    Tendsto (fun T => lag β (online w₀ α u) T) atTop (𝓝 0)
      ↔ Tendsto (fun t => α t • u t) atTop (𝓝 0) := by
  have hβ0 : ∀ t, 0 < β t := fun t => lt_of_lt_of_le hmin (hlo t)
  constructor
  · intro h
    have hl : Tendsto (fun t => ‖lag β (online w₀ α u) t‖) atTop (𝓝 0) := by
      simpa using h.norm
    have hl' : Tendsto (fun t => ‖lag β (online w₀ α u) (t + 1)‖) atTop (𝓝 0) :=
      hl.comp (tendsto_add_atTop_nat 1)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (by simpa using (hl'.const_mul βmin⁻¹).add hl)
    rw [tracking_inverse (fun k => (hβ0 k).ne') w₀ α u t]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hβ0 t).le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin (hlo t)) (norm_nonneg _)
  · intro h
    have hmax0 : 0 ≤ βmax := le_trans hmin.le (le_trans (hlo 0) (hhi 0))
    have hb : Tendsto (fun t => βmax * ‖α t • u t‖) atTop (𝓝 0) := by
      simpa using (h.norm).const_mul βmax
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_contraction hmax0 hmax (fun _ => norm_nonneg _) (fun t => ?_) hb
    rw [lag_online_succ, norm_smul, Real.norm_of_nonneg (hβ0 t).le]
    calc β t * ‖lag β (online w₀ α u) t + α t • u t‖
        ≤ β t * (‖lag β (online w₀ α u) t‖ + ‖α t • u t‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (hβ0 t).le
      _ ≤ βmax * (‖lag β (online w₀ α u) t‖ + ‖α t • u t‖) :=
          mul_le_mul_of_nonneg_right (hhi t) (by positivity)
      _ = βmax * ‖lag β (online w₀ α u) t‖ + βmax * ‖α t • u t‖ := by ring

/-- `Σ_T → 0 ⇔ α_t u_t → 0` in norm under uniform schedule bounds `0 < βmin ≤ β_t ≤ βmax < 1`
(end of the proof of `thm:geometry_energy`). -/
theorem histCov_tendsto_zero_iff {β : ℕ → ℝ} {βmin βmax : ℝ} (hmin : 0 < βmin) (hmax : βmax < 1)
    (hlo : ∀ t, βmin ≤ β t) (hhi : ∀ t, β t ≤ βmax) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) :
    Tendsto (fun T => histCov β (online w₀ α u) T) atTop (𝓝 0)
      ↔ Tendsto (fun t => α t • u t) atTop (𝓝 0) := by
  have hβ0 : ∀ t, 0 < β t := fun t => lt_of_lt_of_le hmin (hlo t)
  have hβ1 : ∀ t, β t < 1 := fun t => lt_of_le_of_lt (hhi t) hmax
  set w := online w₀ α u with hw
  constructor
  · intro h
    have hn : Tendsto (fun T => ‖histCov β w T‖) atTop (𝓝 0) := by simpa using h.norm
    have h1max : 0 < 1 - βmax := sub_pos.mpr hmax
    have hl2 : Tendsto (fun T => ‖lag β w (T + 1)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun T => ?_)
        (by simpa using (hn.comp (tendsto_add_atTop_nat 1)).const_mul (βmax / (1 - βmax)))
      have h1 := lag_sq_le_norm_histCov hβ0 hβ1 w (by omega : 1 ≤ T + 1)
      simp only [Nat.add_sub_cancel] at h1
      have hfrac : β T / (1 - β T) ≤ βmax / (1 - βmax) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hβ1 T)) h1max]
        have := hhi T
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))
    have hl' : Tendsto (fun T => ‖lag β w (T + 1)‖) atTop (𝓝 0) := by
      have := hl2.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    have hl : Tendsto (fun T => ‖lag β w T‖) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hl'
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (by simpa using (hl'.const_mul βmin⁻¹).add hl)
    rw [tracking_inverse (fun k => (hβ0 k).ne') w₀ α u t]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hβ0 t).le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin (hlo t)) (norm_nonneg _)
  · intro h
    have hmax0 : 0 ≤ βmax := le_trans hmin.le (le_trans (hlo 0) (hhi 0))
    have hb : Tendsto (fun t => βmax * ‖α t • u t‖) atTop (𝓝 0) := by
      simpa using (h.norm).const_mul βmax
    have hl : Tendsto (fun t => ‖lag β w t‖) atTop (𝓝 0) := by
      refine tendsto_zero_of_contraction hmax0 hmax (fun _ => norm_nonneg _) (fun t => ?_) hb
      rw [hw, lag_online_succ, norm_smul, Real.norm_of_nonneg (hβ0 t).le]
      calc β t * (‖lag β (online w₀ α u) t + α t • u t‖)
          ≤ β t * (‖lag β (online w₀ α u) t‖ + ‖α t • u t‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (hβ0 t).le
        _ ≤ βmax * (‖lag β (online w₀ α u) t‖ + ‖α t • u t‖) :=
            mul_le_mul_of_nonneg_right (hhi t) (by positivity)
        _ = βmax * ‖lag β (online w₀ α u) t‖ + βmax * ‖α t • u t‖ := by ring
    have hl2 : Tendsto (fun t => (1 - βmin) / βmin * ‖lag β w (t + 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hl.comp (tendsto_add_atTop_nat 1)).pow 2).const_mul ((1 - βmin) / βmin)
    have hS : Tendsto (fun T => ‖histCov β w T‖) atTop (𝓝 0) := by
      refine tendsto_zero_of_contraction hmax0 hmax (fun _ => norm_nonneg _) (fun T => ?_) hl2
      rw [geometry_recursion (fun k => (hβ0 k).ne')]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hβ0 T).le,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (hβ1 T).le) (hβ0 T).le)]
      have hfrac : (1 - β T) / β T ≤ (1 - βmin) / βmin := by
        rw [div_le_div_iff₀ (hβ0 T) hmin]
        have := hlo T
        nlinarith
      refine add_le_add (mul_le_mul_of_nonneg_right (hhi T) (norm_nonneg _)) ?_
      exact (mul_le_mul_of_nonneg_left (norm_outer_le _)
        (div_nonneg (sub_nonneg.mpr (hβ1 T).le) (hβ0 T).le)).trans
        (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hS

/-- Aligned updates `u_t = G e` (`‖e‖ = 1`, `α_t ≥ 0`, `G ≥ 0`) attain
`eq:geometry_aligned_bound` with equality. -/
theorem geometry_aligned_attained {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) {G : ℝ} (hG : 0 ≤ G)
    (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) {e : E} (he : ‖e‖ = 1) (T : ℕ) :
    2 * histMin β (online w₀ α (fun _ => G • e)) T
      = G ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j := by
  have hcp := compression_potential (fun t => (hβ0 t).ne') (online w₀ α (fun _ => G • e)) T
  rw [hcp, mul_sum]
  have hlag : ∀ t, 2 * ((1 - β t) / (2 * β t) * retProd β (t + 1) T
        * ‖lag β (online w₀ α (fun _ => G • e)) (t + 1)‖ ^ 2)
      = G ^ 2 * (lagWeight β T t * (∑ i ∈ range (t + 1), retProd β i (t + 1) * α i) ^ 2) := by
    intro t
    rw [lag_norm_eq_of_const (fun k => (hβ0 k).le) hG w₀ hα he (t + 1)]
    have hsum : ∑ i ∈ range (t + 1), α i * retProd β i (t + 1)
        = ∑ i ∈ range (t + 1), retProd β i (t + 1) * α i :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]
    unfold lagWeight
    ring
  rw [sum_congr rfl fun t _ => hlag t, ← mul_sum,
    ← kernel_quadratic (fun t => (hβ0 t).ne') α T]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- B.8: the two quantitative limsup inequalities for bounded step increments.
The boundedness hypothesis is explicit because real-valued limsup is not an
extended-real limsup for unbounded sequences. -/
theorem lag_limsup_bounds {β : ℕ → ℝ} {βmin βmax : ℝ} (hmin : 0 < βmin) (hmax : βmax < 1)
    (hlo : ∀ t, βmin ≤ β t) (hhi : ∀ t, β t ≤ βmax) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (hbounded : ∃ M : ℝ, ∀ t, ‖α t • u t‖ ≤ M) :
    limsup (fun t => ‖lag β (online w₀ α u) t‖) atTop ≤
      βmax / (1 - βmax) * limsup (fun t => ‖α t • u t‖) atTop ∧
    limsup (fun t => ‖α t • u t‖) atTop ≤
      (1 + βmin⁻¹) * limsup (fun t => ‖lag β (online w₀ α u) t‖) atTop := by
  let l : ℕ → ℝ := fun t => ‖lag β (online w₀ α u) t‖
  let a : ℕ → ℝ := fun t => ‖α t • u t‖
  change limsup l atTop ≤ βmax / (1 - βmax) * limsup a atTop ∧
    limsup a atTop ≤ (1 + βmin⁻¹) * limsup l atTop
  have hβ0 : ∀ t, 0 < β t := fun t => hmin.trans_le (hlo t)
  have hb : 0 < βmax := (hβ0 0).trans_le (hhi 0)
  have hrec : ∀ t, l (t + 1) ≤ βmax * (l t + a t) := by
    intro t
    dsimp [l, a]
    rw [lag_online_succ, norm_smul, Real.norm_of_nonneg (hβ0 t).le]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hβ0 t).le).trans
      (mul_le_mul_of_nonneg_right (hhi t) (by positivity))
  have hinv : ∀ t, a t ≤ βmin⁻¹ * l (t + 1) + l t := by
    intro t
    dsimp [a, l]
    rw [tracking_inverse (fun k => (hβ0 k).ne') w₀ α u t]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hβ0 t).le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin (hlo t)) (norm_nonneg _)
  obtain ⟨M, hM⟩ := hbounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let C := βmax / (1 - βmax) * M
  have hC0 : 0 ≤ C := mul_nonneg (div_nonneg hb.le (sub_pos.mpr hmax).le) hM0
  have hCeq : βmax * (C + M) = C := by
    dsimp [C]; field_simp [show 1 - βmax ≠ 0 by linarith] <;> ring
  have hbound : ∀ t, l t ≤ C := by
    intro t
    induction t with
    | zero => simpa [l] using hC0
    | succ t ih =>
      calc l (t + 1) ≤ βmax * (l t + a t) := hrec t
        _ ≤ βmax * (C + M) := mul_le_mul_of_nonneg_left (add_le_add ih (hM t)) hb.le
        _ = C := hCeq
  have hlu : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) l := ⟨C, by
    change ∀ᶠ t in (atTop : Filter ℕ), l t ≤ C
    exact Eventually.of_forall hbound⟩
  have hau : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) a := ⟨M, by
    change ∀ᶠ t in (atTop : Filter ℕ), a t ≤ M
    exact Eventually.of_forall hM⟩
  have hll : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) l := ⟨0, by
    change ∀ᶠ t in (atTop : Filter ℕ), 0 ≤ l t
    exact Eventually.of_forall fun t => norm_nonneg _⟩
  have hal : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) a := ⟨0, by
    change ∀ᶠ t in (atTop : Filter ℕ), 0 ≤ a t
    exact Eventually.of_forall fun t => norm_nonneg _⟩
  have hshiftu : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun t => l (t + 1)) :=
    ⟨C, by
      change ∀ᶠ t in (atTop : Filter ℕ), l (t + 1) ≤ C
      exact Eventually.of_forall fun t => hbound (t + 1)⟩
  have hshiftl : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun t => l (t + 1)) :=
    ⟨0, by
      change ∀ᶠ t in (atTop : Filter ℕ), 0 ≤ l (t + 1)
      exact Eventually.of_forall fun t => norm_nonneg _⟩
  have hlim : limsup l atTop ≤ βmax * (limsup l atTop + limsup a atTop) := by
    nth_rw 1 [← limsup_nat_add l 1]
    refine (limsup_le_iff hshiftl.isCobounded_le hshiftu).2 ?_
    intro y hy
    let δ := (y - βmax * (limsup l atTop + limsup a atTop)) / (2 * βmax + 1)
    have hd : 0 < δ := div_pos (sub_pos.mpr hy) (by linarith)
    have heq : δ * (2 * βmax + 1) = y - βmax * (limsup l atTop + limsup a atTop) := by
      dsimp [δ]; field_simp [show 2 * βmax + 1 ≠ 0 by linarith]
    have hl := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup l atTop) hd) hlu
    have ha := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup a atTop) hd) hau
    filter_upwards [hl, ha] with t ht hu
    have hh := hrec t
    have hm := mul_le_mul_of_nonneg_left (show l t + a t ≤ limsup l atTop + δ + (limsup a atTop + δ) by linarith) hb.le
    linarith
  constructor
  · have hd : 0 < 1 - βmax := sub_pos.mpr hmax
    calc limsup l atTop ≤ βmax * limsup a atTop / (1 - βmax) :=
          (le_div_iff₀ hd).2 (by linarith)
      _ = βmax / (1 - βmax) * limsup a atTop := by ring
  · refine (limsup_le_iff hal.isCobounded_le hau).2 ?_
    intro y hy
    let δ := (y - (1 + βmin⁻¹) * limsup l atTop) / (2 + βmin⁻¹)
    have hi : 0 ≤ βmin⁻¹ := inv_nonneg.mpr hmin.le
    have hd : 0 < δ := div_pos (sub_pos.mpr hy) (by linarith)
    have heq : δ * (2 + βmin⁻¹) = y - (1 + βmin⁻¹) * limsup l atTop := by
      dsimp [δ]; field_simp [show 2 + βmin⁻¹ ≠ 0 by linarith]
    have hl := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup l atTop) hd) hlu
    have hl' := (tendsto_add_atTop_nat 1).eventually hl
    filter_upwards [hl, hl'] with t ht ht'
    have hm := mul_le_mul_of_nonneg_left ht'.le hi
    have hh := hinv t
    linarith

end

end EMA
