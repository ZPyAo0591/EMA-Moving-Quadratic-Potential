/-
Remaining deterministic claims of appendices B–C about `Σ_T` (material claims, not counted as
inventory results). They are deterministic prerequisites of `thm:explicit_history`.

* `geometry_work`       : `eq:geometry_work` (operator identity, every `T₀ ≤ T`, any `β`).
* `dispersion_energy`   : `eq:dispersion_energy`,
  `tr Σ_T = ∑_{t<T} β^{T-t}(1-β^{T-t})(2α_t⟪ℓ_t,u_t⟫ + α_t²‖u_t‖²)`.
* `range_histCov`       : `range Σ_T = span{u_0,…,u_{T-1}}` (`0<β<1`, `α_t ≠ 0` for `t<T`,
  finite-dimensional `E`).
* `histCov_tendsto_zero_iff` : `Σ_T → 0 ⇔ α_t u_t → 0` (operator norm, `0<β<1`).
* `geometry_constant_exact_attained` : constant aligned updates attain
  `eq:geometry_constant_exact_bound` with equality.

Here `ℓ_t = w̃_t - w_t = lag β w t`, and `x yᵀ` is `InnerProductSpace.rankOne ℝ x y`.
-/
import EMA.Geometry.Dispersion
import EMA.Geometry.KernelFactors

namespace EMA

open Finset Filter Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The work operator `α_t(ℓ_t u_tᵀ + u_t ℓ_tᵀ) + α_t² u_t u_tᵀ` of `eq:geometry_work`. -/
def workOp (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) : E →L[ℝ] E :=
  α t • (InnerProductSpace.rankOne ℝ (lag β (online w₀ α u) t) (u t)
      + InnerProductSpace.rankOne ℝ (u t) (lag β (online w₀ α u) t))
    + (α t ^ 2) • outer (u t)

lemma inner_workOp_apply (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) (v : E) :
    inner ℝ v (workOp β w₀ α u t v)
      = 2 * α t * inner ℝ v (lag β (online w₀ α u) t) * inner ℝ v (u t)
        + α t ^ 2 * inner ℝ v (u t) ^ 2 := by
  simp only [workOp, _root_.add_apply, _root_.smul_apply,
    InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right, inner_outer_self]
  rw [real_inner_comm (u t) v, real_inner_comm (lag β (online w₀ α u) t) v]
  ring

lemma isSymm_workOp (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    IsSymm (workOp β w₀ α u t) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, workOp, _root_.add_apply,
    _root_.smul_apply, InnerProductSpace.rankOne_apply, outer_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring_nf
  simp only [real_inner_comm]
  ring

/-- `vᵀ Σ_T v = 2 Q_T(w̃_T; v vᵀ)`. -/
lemma inner_histCov_eq_histPot (β : ℝ) (w : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (histCov β w T v) = 2 * histPot β (outer v) w T (ema β w T) := by
  rw [inner_histCov_apply, histPot, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [quadPot_comm, quadPot, inner_outer_self, real_inner_comm]; ring

/-- **`eq:geometry_work`**: for every `T₀ ≤ T` and every real `β`,
`Σ_T = β^{T-T₀}(Σ_{T₀} + (1-β^{T-T₀}) ℓ_{T₀}ℓ_{T₀}ᵀ)
  + ∑_{t=T₀}^{T-1} β^{T-t}(1-β^{T-t}) [α_t(ℓ_t u_tᵀ + u_t ℓ_tᵀ) + α_t² u_t u_tᵀ]`. -/
theorem geometry_work (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    histCov β (online w₀ α u) T
      = β ^ (T - T₀) • (histCov β (online w₀ α u) T₀
          + (1 - β ^ (T - T₀)) • outer (lag β (online w₀ α u) T₀))
        + ∑ t ∈ Ico T₀ T, (β ^ (T - t) * (1 - β ^ (T - t))) • workOp β w₀ α u t := by
  set w := online w₀ α u with hw
  have hR : IsSymm (β ^ (T - T₀) • (histCov β w T₀ + (1 - β ^ (T - T₀)) • outer (lag β w T₀))
      + ∑ t ∈ Ico T₀ T, (β ^ (T - t) * (1 - β ^ (T - t))) • workOp β w₀ α u t) :=
    isSymm_add (isSymm_smul _ (isSymm_add (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_outer _))))
      (isSymm_sum _ _ fun t _ => isSymm_smul _ (isSymm_workOp _ _ _ _ _))
  have hS := isSymm_sub (isSymm_histCov β w T) hR
  have h0 := (LinearMap.IsSymmetric.inner_map_self_eq_zero hS).mp (by
    intro v
    simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, inner_sub_left]
    rw [sub_eq_zero, real_inner_comm v (histCov β w T v)]
    conv_rhs => rw [real_inner_comm]
    -- left side through `eq:energy_dispersion` with `H = v vᵀ`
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

/-- **`eq:dispersion_energy`**: `tr Σ_T = ∑_{t<T} β^{T-t}(1-β^{T-t})(2α_t⟪ℓ_t,u_t⟫ + α_t²‖u_t‖²)`
(finite-dimensional `E`, any real `β`, every `T`; this is the trace of `eq:geometry_work` at
`T₀ = 0`). -/
theorem dispersion_energy [FiniteDimensional ℝ E] (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (T : ℕ) :
    LinearMap.trace ℝ E (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
      = ∑ t ∈ range T, β ^ (T - t) * (1 - β ^ (T - t))
          * (2 * α t * inner ℝ (lag β (online w₀ α u) t) (u t) + α t ^ 2 * ‖u t‖ ^ 2) := by
  rw [trace_histCov, histMin,
    energy_dispersion β (isSymmetric_id (E := E)) (online w₀ α u) (Nat.zero_le T)]
  simp only [Nat.sub_zero, histPot, zero_add, range_one, sum_singleton, weight_zero_right,
    pow_zero, ema_zero, quadPot_self, mul_zero, Nat.Ico_zero_eq_range]
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hc := potential_work (isSymmetric_id (E := E)) β w₀ α u t
  rw [centerWork] at hc
  rw [hc]
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  ring

/-- `range Σ_T = span{u_0, …, u_{T-1}}` for `0 < β < 1` and nonzero learning rates (the paper's
`α_t > 0`); finite-dimensional `E`. Without `α_t ≠ 0` the correct statement is
`range Σ_T = span{α_t u_t}` (a zero step removes `u_t`). -/
theorem range_histCov [FiniteDimensional ℝ E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E)
    {α : ℕ → ℝ} (u : ℕ → E) (T : ℕ) (hα : ∀ t < T, α t ≠ 0) :
    LinearMap.range (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
      = Submodule.span ℝ (u '' Set.Iio T) := by
  set R := LinearMap.range (histCov β (online w₀ α u) T : E →ₗ[ℝ] E)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, geometry_kernel hβ0.ne']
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
    rw [inner_histCov_kernel hβ0.ne'] at h0
    have hk := (kernel_posDef hβ0 hβ1 (fun i => α i * inner ℝ v (u i)) T).2
      (by rw [← h0]) i
      (Set.mem_Iio.mp hi)
    exact (mul_eq_zero.mp hk).resolve_left (hα i (Set.mem_Iio.mp hi))

/-- A nonnegative sequence with `a_{n+1} ≤ c a_n + b_n`, `0 ≤ c < 1`, `b_n → 0` tends to `0`. -/
lemma tendsto_zero_of_contraction {a b : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : ∀ n, 0 ≤ a n) (hrec : ∀ n, a (n + 1) ≤ c * a n + b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε * (1 - c) / 2 := by have : 0 < 1 - c := by linarith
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

/-- `‖ℓ_T‖² ≤ β/(1-β) ‖Σ_T‖` (from `eq:geometry_terminal`). -/
lemma lag_sq_le_norm_histCov {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℕ → E) (T : ℕ) :
    ‖lag β w T‖ ^ 2 ≤ β / (1 - β) * ‖histCov β w T‖ := by
  set l := lag β w T
  have h := (loewner_le_iff (isSymm_outer _) (isSymm_smul _ (isSymm_histCov _ _ _))).mp
    (geometry_terminal hβ0 hβ1 w T) l
  rw [inner_outer_self, _root_.smul_apply, inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0.le (by linarith)
  have h2 : inner ℝ l (histCov β w T l) ≤ ‖histCov β w T‖ * ‖l‖ ^ 2 := by
    calc inner ℝ l (histCov β w T l) ≤ ‖l‖ * ‖histCov β w T l‖ := real_inner_le_norm _ _
      _ ≤ ‖l‖ * (‖histCov β w T‖ * ‖l‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖histCov β w T‖ * ‖l‖ ^ 2 := by ring
  have h3 : (‖l‖ ^ 2) ^ 2 ≤ (β / (1 - β) * ‖histCov β w T‖) * ‖l‖ ^ 2 := by
    calc (‖l‖ ^ 2) ^ 2 ≤ β / (1 - β) * inner ℝ l (histCov β w T l) := h
      _ ≤ β / (1 - β) * (‖histCov β w T‖ * ‖l‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by ring
  rcases (sq_nonneg ‖l‖).lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; exact mul_nonneg hc (norm_nonneg _)

/-- `Σ_T → 0 ⇔ α_t u_t → 0` in norm, for fixed `β ∈ (0,1)` (end of the proof of
`thm:geometry_energy`). -/
theorem histCov_tendsto_zero_iff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) :
    Tendsto (fun T => histCov β (online w₀ α u) T) atTop (𝓝 0)
      ↔ Tendsto (fun t => α t • u t) atTop (𝓝 0) := by
  set w := online w₀ α u with hw
  constructor
  · intro h
    have hn : Tendsto (fun T => ‖histCov β w T‖) atTop (𝓝 0) := by
      simpa using h.norm
    -- `‖ℓ_T‖² → 0`, hence `ℓ_T → 0`
    have hl2 : Tendsto (fun T => ‖lag β w T‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun T => lag_sq_le_norm_histCov hβ0 hβ1 w T) ?_
      simpa using hn.const_mul (β / (1 - β))
    have hl : Tendsto (fun T => lag β w T) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := hl2.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    have hl' : Tendsto (fun T => lag β w (T + 1)) atTop (𝓝 0) :=
      hl.comp (tendsto_add_atTop_nat 1)
    have := (hl'.const_smul β⁻¹).sub hl
    simp only [smul_zero, sub_zero] at this
    refine this.congr fun t => ?_
    exact (tracking_inverse hβ0.ne' w₀ α u t).symm
  · intro h
    have hb : Tendsto (fun t => β * ‖α t • u t‖) atTop (𝓝 0) := by
      simpa using (h.norm).const_mul β
    -- `‖ℓ_{t+1}‖ ≤ β‖ℓ_t‖ + β‖α_t u_t‖`
    have hl : Tendsto (fun t => ‖lag β w t‖) atTop (𝓝 0) := by
      refine tendsto_zero_of_contraction hβ0.le hβ1 (fun _ => norm_nonneg _) (fun t => ?_) hb
      rw [hw, lag_online_succ, norm_smul, Real.norm_of_nonneg hβ0.le, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hβ0.le
    have hl2 : Tendsto (fun t => (1 - β) / β * ‖lag β w (t + 1)‖ ^ 2) atTop (𝓝 0) := by
      have := ((hl.comp (tendsto_add_atTop_nat 1)).pow 2).const_mul ((1 - β) / β)
      simpa using this
    -- `‖Σ_{T+1}‖ ≤ β‖Σ_T‖ + (1-β)/β ‖ℓ_{T+1}‖²`
    have hS : Tendsto (fun T => ‖histCov β w T‖) atTop (𝓝 0) := by
      refine tendsto_zero_of_contraction hβ0.le hβ1 (fun _ => norm_nonneg _) (fun T => ?_) hl2
      rw [geometry_recursion hβ0.ne']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
        Real.norm_of_nonneg (div_nonneg (by linarith) hβ0.le)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (norm_outer_le _) (div_nonneg (by linarith) hβ0.le))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hS

/-- Constant aligned updates `u_t = G e` (`‖e‖ = 1`, `α_t = α ≥ 0`, `G ≥ 0`) attain
`eq:geometry_constant_exact_bound` with equality:
`2c_T = tr Σ_T = α²βG²/(1-β)² ((1-β^T)(1+β^{T+1}) - 2T(1-β)β^T)`. -/
theorem geometry_constant_exact_attained {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {G α : ℝ}
    (hG : 0 ≤ G) (hα : 0 ≤ α) (w₀ : E) {e : E} (he : ‖e‖ = 1) (T : ℕ) :
    2 * histMin β (online w₀ (fun _ => α) (fun _ => G • e)) T
      = α ^ 2 * β * G ^ 2 / (1 - β) ^ 2
          * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hcp := compression_potential hβ0.ne' (online w₀ (fun _ => α) (fun _ => G • e)) T
  rw [← sum_Icc_one_eq_sum_range (M := ℝ)
    (fun t => β ^ (T - t) * ‖lag β (online w₀ (fun _ => α) (fun _ => G • e)) t‖ ^ 2) T] at hcp
  rw [hcp]
  simp_rw [lag_norm_eq_of_const hβ0.le hG w₀ (fun _ => hα) he]
  have hs : ∀ s : ℕ, (∑ i ∈ range s, α * β ^ (s - i)) = α * β * (1 - β ^ s) / (1 - β) := by
    intro s
    rw [← mul_sum, eq_div_iff h1β, mul_assoc, mul_comm (∑ i ∈ range s, β ^ (s - i)),
      geom_sum_shift]; ring
  have hterm : ∀ s : ℕ, β ^ (T - s) * (G * ∑ i ∈ range s, α * β ^ (s - i)) ^ 2
      = (G * α * β / (1 - β)) ^ 2 * (β ^ (T - s) * (1 - β ^ s) ^ 2) := by
    intro s; rw [hs]; ring
  rw [sum_congr rfl fun s _ => hterm s, ← mul_sum, ← dispersion_profile]
  field_simp

end

end EMA
