/-
Historical covariance `Σ_T` in Proposition B.2 for a general deterministic schedule `β : ℕ → ℝ`.

* `historical_center_shift` : `∑ q_{T,t} (w_t - z)(w_t - z)ᵀ = Σ_T + (w̃_T - z)(w̃_T - z)ᵀ`.
* `geometry_recursion`      : `Σ_{T+1} = β_T Σ_T + ((1 - β_T) / β_T) ℓ_{T+1} ℓ_{T+1}ᵀ`.
* `geometry_tracking`       : `Σ_T = ∑_{t<T} ((1 - β_t) / β_t) β_{t+1:T} ℓ_{t+1} ℓ_{t+1}ᵀ`.
* `histPot_ema_eq_trace`    : `Q_T(w̃_T; H) = ½ tr(H Σ_T)`.
* `quadratic_identity`      : `Q_T(z; H) = ½ tr(H Σ_T) + ½ (z - w̃_T)ᵀ H (z - w̃_T)`.
* `histPot_argmin_psd`, `histPot_unbounded_below`, `histPot_outer_min`,
  `historical_covariance`, `histPot_argmin_unique_iff`.
-/
import EMA.Auxiliary.Loewner
import EMA.Auxiliary.WeightedMoments
import EMA.Geometry.HistoricalPotential
import EMA.Tracking.Variational

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isSymm_histCov (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) : IsSymm (histCov β w T) :=
  isSymm_sum_smul_outer _ _ _

lemma isSymm_updateEnergy (β : ℕ → ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) :
    IsSymm (updateEnergy β α u T) :=
  isSymm_sum_smul_outer _ _ _

@[simp] lemma histCov_zero (β : ℕ → ℝ) (w : ℕ → E) : histCov β w 0 = 0 := by
  simp [histCov, weight, ema]

/-- Coefficient of the lag outer product at time `t + 1` in `eq:geometry_tracking`:
`((1 - β_t) / β_t) β_{t+1:T}`. -/
def lagWeight (β : ℕ → ℝ) (T t : ℕ) : ℝ :=
  ((1 - β t) / β t) * retProd β (t + 1) T

theorem lagWeight_succ (β : ℕ → ℝ) {T t : ℕ} (ht : t < T) :
    lagWeight β (T + 1) t = β T * lagWeight β T t := by
  unfold lagWeight
  rw [retProd_succ_right β (by omega : t + 1 ≤ T)]
  ring

@[simp] theorem lagWeight_last (β : ℕ → ℝ) (T : ℕ) :
    lagWeight β (T + 1) T = (1 - β T) / β T := by
  simp [lagWeight]

theorem lagWeight_pos {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (T t : ℕ) : 0 < lagWeight β T t :=
  mul_pos (div_pos (sub_pos.mpr (hβ1 t)) (hβ0 t)) (retProd_pos hβ0 _ _)

/-- The EMA specialization of the weighted parallel-axis identity. -/
theorem historical_center_shift (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) (z : E) :
    ∑ t ∈ range (T + 1), weight β T t • outer (w t - z)
      = histCov β w T + outer (ema β w T - z) := by
  have h := weighted_parallel_axis (range (T + 1)) (weight β T) w (weight_sum β T) z
  rw [← ema_eq_weighted β w T] at h
  unfold histCov
  rw [← h]; abel

/-- `eq:geometry_recursion`:
`Σ_{T+1} = β_T Σ_T + ((1 - β_T) / β_T) ℓ_{T+1} ℓ_{T+1}ᵀ`. -/
theorem geometry_recursion {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) (w : ℕ → E) (T : ℕ) :
    histCov β w (T + 1)
      = β T • histCov β w T + ((1 - β T) / β T) • outer (lag β w (T + 1)) := by
  have h1 : histCov β w (T + 1)
      = β T • ∑ t ∈ range (T + 1), weight β T t • outer (w t - ema β w (T + 1))
        + (1 - β T) • outer (w (T + 1) - ema β w (T + 1)) := by
    unfold histCov
    rw [sum_range_succ (n := T + 1), weight_succ_self, smul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht)), mul_smul]
  have h2 := historical_center_shift β w T (ema β w (T + 1))
  have h3 : ema β w T - ema β w (T + 1) = ((1 - β T) / β T) • lag β w (T + 1) := by
    rw [← neg_sub, ema_increment hβ, neg_smul, neg_neg]
  have h4 : w (T + 1) - ema β w (T + 1) = -lag β w (T + 1) := by
    simp [lag]
  rw [h1, h2, smul_add, h3, h4, outer_smul, outer_neg]
  have hb := hβ T
  set c := (1 - β T) / β T with hc
  have hs : β T * c ^ 2 + (1 - β T) = c := by rw [hc]; field_simp; ring
  calc _ = β T • histCov β w T + (β T * c ^ 2 + (1 - β T)) • outer (lag β w (T + 1)) := by
        module
    _ = _ := by rw [hs]

/-- `eq:geometry_tracking`:
`Σ_T = ∑_{t<T} ((1 - β_t) / β_t) β_{t+1:T} (w̃_{t+1} - w_{t+1})(w̃_{t+1} - w_{t+1})ᵀ`. -/
theorem geometry_tracking {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w : ℕ → E) (T : ℕ) :
    histCov β w T = ∑ t ∈ range T, lagWeight β T t • outer (lag β w (t + 1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [geometry_recursion hβ, ih, sum_range_succ, lagWeight_last, smul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [lagWeight_succ β (mem_range.mp ht), mul_smul]

/-- Quadratic form of `Σ_T` through the lags. -/
theorem inner_histCov_lag {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (histCov β w T v) =
      ∑ t ∈ range T, lagWeight β T t * inner ℝ v (lag β w (t + 1)) ^ 2 := by
  rw [geometry_tracking hβ]
  simp only [_root_.smul_apply, inner_smul_right, sum_apply, inner_sum, inner_outer_self]

private lemma comp_sum_smul_outer {ι : Type*} (H : E →L[ℝ] E) (s : Finset ι) (c : ι → ℝ)
    (x : ι → E) :
    H ∘L (∑ i ∈ s, c i • outer (x i)) = ∑ i ∈ s, c i • (H ∘L outer (x i)) := by
  ext v
  simp [map_sum, map_smul]

/-- `tr(H ∑ cᵢ xᵢ xᵢᵀ) = ∑ cᵢ xᵢᵀ H xᵢ`. -/
theorem trace_comp_sum_smul_outer [FiniteDimensional ℝ E] {ι : Type*} (H : E →L[ℝ] E)
    (s : Finset ι) (c : ι → ℝ) (x : ι → E) :
    LinearMap.trace ℝ E ((H ∘L (∑ i ∈ s, c i • outer (x i)) : E →L[ℝ] E) : E →ₗ[ℝ] E)
      = ∑ i ∈ s, c i * inner ℝ (x i) (H (x i)) := by
  rw [comp_sum_smul_outer, ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_comp_outer, smul_eq_mul]

/-- `Q_T(w̃_T; H) = ½ tr(H Σ_T)` (any `H`, finite-dimensional `E`). -/
theorem histPot_ema_eq_trace [FiniteDimensional ℝ E] (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E)
    (T : ℕ) :
    histPot β H w T (ema β w T)
      = (1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  unfold histCov
  rw [trace_comp_sum_smul_outer, histPot, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [quadPot_comm, quadPot]; ring

/-- `eq:quadratic_identity`: `Q_T(z; H) = ½ tr(H Σ_T) + ½ (z - w̃_T)ᵀ H (z - w̃_T)`. -/
theorem quadratic_identity [FiniteDimensional ℝ E] (β : ℕ → ℝ) {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w : ℕ → E) (T : ℕ) (z : E) :
    histPot β H w T z
      = (1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E)
        + (1 / 2) * inner ℝ (z - ema β w T) (H (z - ema β w T)) := by
  rw [histPot_eq_min_add β hH w T z, histPot_ema_eq_trace]
  rfl

lemma quadPot_nonneg {H : E →L[ℝ] E} (hpos : ∀ x, 0 ≤ inner ℝ x (H x)) (c z : E) :
    0 ≤ quadPot H c z := by
  unfold quadPot; have := hpos (z - c); positivity

/-- `H ⪰ 0`: `argmin_z Q_T(z; H) = w̃_T + ker H` and `min_z Q_T(z; H) = ½ tr(H Σ_T)`. -/
theorem histPot_argmin_psd [FiniteDimensional ℝ E] (β : ℕ → ℝ) {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ inner ℝ x (H x)) (w : ℕ → E) (T : ℕ) :
    {z | ∀ y, histPot β H w T z ≤ histPot β H w T y}
        = {z | ∃ k, H k = 0 ∧ z = ema β w T + k} ∧
      IsLeast (Set.range (histPot β H w T))
        ((1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
  have hmin : ∀ z, histPot β H w T (ema β w T) ≤ histPot β H w T z := by
    intro z
    rw [histPot_eq_min_add β hH w T z]
    linarith [quadPot_nonneg hpos (ema β w T) z]
  have hzero : ∀ z, quadPot H (ema β w T) z = 0 ↔ H (z - ema β w T) = 0 := by
    intro z
    rw [← psd_inner_eq_zero_iff hH hpos, quadPot]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨z - ema β w T, ?_, by abel⟩
      rw [← hzero]
      have h1 := hz (ema β w T)
      rw [histPot_eq_min_add β hH w T z] at h1
      linarith [quadPot_nonneg hpos (ema β w T) z]
    · rintro ⟨k, hk, rfl⟩ y
      have : quadPot H (ema β w T) (ema β w T + k) = 0 := by
        rw [hzero]; simpa using hk
      rw [histPot_eq_min_add β hH w T (ema β w T + k), this, add_zero]
      exact hmin y
  · rw [← histPot_ema_eq_trace]
    exact ⟨⟨_, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hmin y⟩

/-- Symmetric `H` that is not `⪰ 0`: `inf_z Q_T(z; H) = -∞`. -/
theorem histPot_unbounded_below (β : ℕ → ℝ) {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hneg : ¬ ∀ x, 0 ≤ inner ℝ x (H x)) (w : ℕ → E) (T : ℕ) :
    ¬ BddBelow (Set.range (histPot β H w T)) := by
  simp only [not_forall, not_le] at hneg
  obtain ⟨v, hv⟩ := hneg
  rintro ⟨M, hM⟩
  set m := histPot β H w T (ema β w T)
  set a := inner ℝ v (H v)
  set k := 2 * (|m| + |M| + 1) / (-a)
  have hk : 0 ≤ k := by
    have : 0 < -a := by linarith
    positivity
  set r := Real.sqrt k
  have hr : r ^ 2 = k := Real.sq_sqrt hk
  have hval : histPot β H w T (ema β w T + r • v) = m + r ^ 2 * ((1 / 2) * a) := by
    rw [histPot_eq_min_add β hH w T]
    congr 1
    rw [quadPot_of_sub_eq H (c' := 0) (z' := v) (r := r) (by simp)]
    simp [quadPot, a]
  have h1 := hM ⟨ema β w T + r • v, rfl⟩
  rw [hval, hr] at h1
  have ha : a ≠ 0 := ne_of_lt hv
  have hka : k * a = -(2 * (|m| + |M| + 1)) := by
    simp only [k]
    rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr ha)]; ring
  have : m + k * ((1 / 2) * a) = m - (|m| + |M| + 1) := by linarith
  rw [this] at h1
  linarith [le_abs_self m, neg_abs_le M]

/-- `min_z Q_T(z; v vᵀ) = ½ vᵀ Σ_T v`. -/
theorem histPot_outer_min (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) (v : E) :
    IsLeast (Set.range (histPot β (outer v) w T)) ((1 / 2) * inner ℝ v (histCov β w T v)) := by
  have hpos : ∀ x, 0 ≤ inner ℝ x (outer v x) := fun x => by
    rw [inner_outer_self]; positivity
  have hval : histPot β (outer v) w T (ema β w T) = (1 / 2) * inner ℝ v (histCov β w T v) := by
    rw [inner_histCov_apply, histPot, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [quadPot_comm, quadPot, inner_outer_self, real_inner_comm]; ring
  rw [← hval]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [histPot_eq_min_add β (isSymm_outer v) w T z]
  linarith [quadPot_nonneg hpos (ema β w T) z]

/-- **Historical covariance in Proposition B.2** (general schedule `β_t ∈ (0, 1)`). -/
theorem historical_covariance [FiniteDimensional ℝ E] {β : ℕ → ℝ} (hβ0 : ∀ k, 0 < β k)
    (_hβ1 : ∀ k, β k < 1) (w : ℕ → E) (T : ℕ) :
    histCov β w T = ∑ t ∈ range T, lagWeight β T t • outer (lag β w (t + 1)) ∧
    (∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ∀ z,
      histPot β H w T z
        = (1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E)
          + (1 / 2) * inner ℝ (z - ema β w T) (H (z - ema β w T))) ∧
    (∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → (∀ x, 0 ≤ inner ℝ x (H x)) →
      {z | ∀ y, histPot β H w T z ≤ histPot β H w T y}
          = {z | ∃ k, H k = 0 ∧ z = ema β w T + k} ∧
        IsLeast (Set.range (histPot β H w T))
          ((1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E))) ∧
    (∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ¬ (∀ x, 0 ≤ inner ℝ x (H x)) →
      ¬ BddBelow (Set.range (histPot β H w T))) :=
  ⟨geometry_tracking (fun k => (hβ0 k).ne') w T, fun _ hH z => quadratic_identity β hH w T z,
    fun _ hH hpos => histPot_argmin_psd β hH hpos w T,
    fun _ hH hneg => histPot_unbounded_below β hH hneg w T⟩

/-- For symmetric `H ⪰ 0`, the minimizer of `Q_T(·; H)` is unique iff `H ≻ 0`. -/
theorem histPot_argmin_unique_iff [FiniteDimensional ℝ E] (β : ℕ → ℝ) {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ inner ℝ x (H x)) (w : ℕ → E)
    (T : ℕ) :
    (∃! z, ∀ y, histPot β H w T z ≤ histPot β H w T y) ↔ ∀ x, x ≠ 0 → 0 < inner ℝ x (H x) := by
  have hset := (histPot_argmin_psd β hH hpos w T).1
  have hmem : ∀ z, (∀ y, histPot β H w T z ≤ histPot β H w T y) ↔
      ∃ k, H k = 0 ∧ z = ema β w T + k := fun z => by
    have := congrArg (z ∈ ·) hset
    simpa using this
  constructor
  · rintro ⟨z, -, huniq⟩ x hx
    refine lt_of_le_of_ne (hpos x) fun h0 => hx ?_
    have hHx : H x = 0 := (psd_inner_eq_zero_iff hH hpos x).mp h0.symm
    have h1 := huniq (ema β w T + x) ((hmem _).mpr ⟨x, hHx, rfl⟩)
    have h2 := huniq (ema β w T) ((hmem _).mpr ⟨0, map_zero H, by simp⟩)
    have := h1.trans h2.symm
    simpa using this
  · intro hpd
    refine ⟨ema β w T, (hmem _).mpr ⟨0, map_zero H, by simp⟩, fun z hz => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (hmem z).mp hz
    by_contra hne
    have hk0 : k ≠ 0 := fun h => hne (by simp [h])
    have := hpd k hk0
    rw [hk, inner_zero_right] at this
    exact lt_irrefl _ this

end

end EMA
