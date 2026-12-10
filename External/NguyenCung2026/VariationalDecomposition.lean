/-
The variational decomposition of Lemma 4 of `nguyencung2026algorithmic` (real-valued case):
for `f ∈ L²(P^N)` and `t > ‖f‖_{L¹}` there is `u ∈ L²(P^N)` such that, with `ψ = f - 𝓛 u`,

  `t · P^N{u ≠ 0} ≤ ‖f‖_{L¹}`   and   `E ψ² ≤ t ‖f‖_{L¹}`.

`u` minimises `Φ(u) = ½ E[u 𝓛 u] + t E|u| - E[f u]` on `L²(P^N)`.

* `exists_minimizer` : an abstract existence theorem (continuous functional, bounded below,
  bounded "mean" on sublevel sets, uniformly convex modulo the mean). Minimising sequences are
  Cauchy after extracting a subsequence along which the means converge; no weak compactness is
  needed.
* `variational_decomposition` : Lemma 4. The pointwise optimality conditions
  (`|ψ| ≤ t`, `ψ u = t|u|`, `E|ψ| ≤ E|f|`) are derived exactly as in the reference, using the
  Dirichlet form `E[(𝓛 u) g] = ½ ∑_k E[∂_k u ∂_k g]`.
-/
import External.NguyenCung2026.HoeffdingOps

namespace EMA

open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- If `0 ≤ α X + α² Y` for all `α ∈ (0,1)`, then `0 ≤ X`. -/
lemma nonneg_of_forall_small {X Y : ℝ} (h : ∀ α : ℝ, 0 < α → α < 1 → 0 ≤ α * X + α ^ 2 * Y) :
    0 ≤ X := by
  by_contra hX
  push_neg at hX
  set α := min (1 / 2 : ℝ) (-X / (2 * (|Y| + 1))) with hα
  have hY1 : 0 < |Y| + 1 := by positivity
  have hα0 : 0 < α := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hαY : α * |Y| ≤ -X / 2 := by
    have h1 : α ≤ -X / (2 * (|Y| + 1)) := min_le_right _ _
    calc α * |Y| ≤ (-X / (2 * (|Y| + 1))) * |Y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (-X / (2 * (|Y| + 1))) * (|Y| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by positivity))
      _ = -X / 2 := by field_simp
  have := h α hα0 hα1
  have hY : α ^ 2 * Y ≤ α * (α * |Y|) := by
    rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left (le_abs_self Y) (sq_nonneg α)
  nlinarith

/-- Existence of a minimiser for a continuous functional which is bounded below, whose
"mean" `m` is controlled by the functional, and which is uniformly convex modulo `m`. -/
theorem exists_minimizer {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (hΦ : Continuous Φ) (m : H →L[ℝ] ℝ) (B C1 C2 c : ℝ) (hc : 0 < c)
    (hB : ∀ w, B ≤ Φ w) (hmean : ∀ w, |m w| ≤ C1 * Φ w + C2)
    (hmid : ∀ v w, c * (‖v - w‖ ^ 2 - (m (v - w)) ^ 2)
      ≤ (Φ v + Φ w) / 2 - Φ ((1 / 2 : ℝ) • (v + w))) :
    ∃ w0, ∀ w, Φ w0 ≤ Φ w := by
  set I := sInf (Set.range Φ) with hI
  have hbdd : BddBelow (Set.range Φ) := ⟨B, by rintro _ ⟨w, rfl⟩; exact hB w⟩
  have hIle : ∀ w, I ≤ Φ w := fun w => csInf_le hbdd ⟨w, rfl⟩
  have hex : ∀ n : ℕ, ∃ w, Φ w < I + 1 / ((n : ℝ) + 1) := by
    intro n
    have : I < I + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (Set.range_nonempty Φ) this
    exact ⟨w, hw⟩
  choose w hw using hex
  set R := |C1| * (|I| + 1) + |C2| with hR
  have hmb : ∀ n, m (w n) ∈ Set.Icc (-R) R := by
    intro n
    have h1 := hmean (w n)
    have h2 : |Φ (w n)| ≤ |I| + 1 := by
      have a1 := hIle (w n); have a2 := hw n
      have a3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [abs_le]; constructor
      · linarith [neg_abs_le I]
      · linarith [le_abs_self I]
    have : |m (w n)| ≤ R := by
      calc |m (w n)| ≤ C1 * Φ (w n) + C2 := h1
        _ ≤ |C1 * Φ (w n)| + |C2| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |C1| * |Φ (w n)| + |C2| := by rw [abs_mul]
        _ ≤ |C1| * (|I| + 1) + |C2| := by gcongr
    exact abs_le.mp this
  obtain ⟨μ0, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-R) R) hmb
  set v : ℕ → H := fun k => w (φ k) with hv
  have hsmall : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  -- the key estimate
  have hkey : ∀ k l, ‖v k - v l‖ ^ 2 ≤ (1 / c) * ((1 / ((φ k : ℝ) + 1) + 1 / ((φ l : ℝ) + 1)) / 2)
      + (m (v k) - m (v l)) ^ 2 := by
    intro k l
    have h1 := hmid (v k) (v l)
    have h2 := hIle ((1 / 2 : ℝ) • (v k + v l))
    have h3 := hw (φ k)
    have h4 := hw (φ l)
    rw [map_sub] at h1
    have h5 : c * (‖v k - v l‖ ^ 2 - (m (v k) - m (v l)) ^ 2)
        ≤ (1 / ((φ k : ℝ) + 1) + 1 / ((φ l : ℝ) + 1)) / 2 := by
      simp only [hv] at h1 h2 ⊢; linarith
    have h6 := div_le_div_of_nonneg_right h5 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at h6
    have h7 : (1 / ((φ k : ℝ) + 1) + 1 / ((φ l : ℝ) + 1)) / 2 / c
        = (1 / c) * ((1 / ((φ k : ℝ) + 1) + 1 / ((φ l : ℝ) + 1)) / 2) := by ring
    linarith
  have hcs : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hmc : CauchySeq fun k => m (v k) := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hmc
    obtain ⟨K1, hK1⟩ := hmc (ε / 2) (by positivity)
    have hev : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < c * (ε ^ 2 / 2) :=
      (tendsto_order.1 hsmall).2 _ (by positivity)
    obtain ⟨K2, hK2⟩ := eventually_atTop.1 hev
    refine ⟨max K1 K2, fun k hk l hl => ?_⟩
    have hk1 : K1 ≤ k := le_of_max_le_left hk
    have hl1 : K1 ≤ l := le_of_max_le_left hl
    have hk2 : K2 ≤ k := le_of_max_le_right hk
    have hl2 : K2 ≤ l := le_of_max_le_right hl
    have e1 := hK2 k hk2
    have e2 := hK2 l hl2
    have e3 : |m (v k) - m (v l)| < ε / 2 := by
      have := hK1 k hk1 l hl1; rwa [Real.dist_eq] at this
    have e4 : (m (v k) - m (v l)) ^ 2 < (ε / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ e3 (abs_nonneg _) (by norm_num)
    have e5 : (1 / c) * ((1 / ((φ k : ℝ) + 1) + 1 / ((φ l : ℝ) + 1)) / 2) < ε ^ 2 / 2 := by
      have hS : (1 / ((φ k : ℝ) + 1) + 1 / ((φ l : ℝ) + 1)) / 2 < c * (ε ^ 2 / 2) := by
        linarith
      have := mul_lt_mul_of_pos_left hS (one_div_pos.mpr hc)
      rwa [← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at this
    have e6 : ‖v k - v l‖ ^ 2 < ε ^ 2 := by
      have := hkey k l; nlinarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le e6
  obtain ⟨w0, hw0⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨w0, fun x => ?_⟩
  have hΦlim : Tendsto (fun k => Φ (v k)) atTop (𝓝 (Φ w0)) := (hΦ.tendsto w0).comp hw0
  have hΦI : Tendsto (fun k => Φ (v k)) atTop (𝓝 I) := by
    have hup : Tendsto (fun k => I + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 I) := by
      simpa using tendsto_const_nhds.add hsmall
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => hIle (v k)) (fun k => (hw (φ k)).le)
  rw [tendsto_nhds_unique hΦlim hΦI]
  exact hIle x

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}
variable (P : Measure 𝒵) [IsProbabilityMeasure P]

/-- `A_k w = w ∘ π_∅ - w ∘ π_{k}` as a continuous linear map `L²(P^N) → L²(P^N ⊗ P^N)`. -/
def replDiff (k : Fin N) :
    Lp ℝ 2 (dataLaw P N) →L[ℝ] Lp ℝ 2 ((dataLaw P N).prod (dataLaw P N)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw ∅ x.2 x.1)
      (mp_pw P ∅)).toContinuousLinearMap
  - (Lp.compMeasurePreservingₗᵢ ℝ (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw {k} x.2 x.1)
      (mp_pw P {k})).toContinuousLinearMap

lemma coeFn_replDiff (k : Fin N) (w : Lp ℝ 2 (dataLaw P N)) :
    replDiff P k w =ᵐ[(dataLaw P N).prod (dataLaw P N)] jointDiff {k} w := by
  have h1 := Lp.coeFn_sub
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw ∅ x.2 x.1)
      (mp_pw P ∅) w)
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw {k} x.2 x.1)
      (mp_pw P {k}) w)
  have h2 : (Lp.compMeasurePreservingₗᵢ ℝ (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw ∅ x.2 x.1)
      (mp_pw P ∅) w : (Fin N → 𝒵) × (Fin N → 𝒵) → ℝ)
      =ᵐ[(dataLaw P N).prod (dataLaw P N)] fun x => w (pw ∅ x.2 x.1) :=
    Lp.coeFn_compMeasurePreserving w (mp_pw P ∅)
  have h3 : (Lp.compMeasurePreservingₗᵢ ℝ (fun x : (Fin N → 𝒵) × (Fin N → 𝒵) => pw {k} x.2 x.1)
      (mp_pw P {k}) w : (Fin N → 𝒵) × (Fin N → 𝒵) → ℝ)
      =ᵐ[(dataLaw P N).prod (dataLaw P N)] fun x => w (pw {k} x.2 x.1) :=
    Lp.coeFn_compMeasurePreserving w (mp_pw P {k})
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [replDiff, ContinuousLinearMap.sub_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [hx1, Pi.sub_apply, hx2, hx3, jointDiff_singleton, pw_empty]

lemma inner_replDiff (k : Fin N) (w v : Lp ℝ 2 (dataLaw P N)) :
    ⟪replDiff P k w, replDiff P k v⟫_ℝ
      = 2 * ∫ s, w s * (v s - intOut P {k} v s) ∂(dataLaw P N) := by
  rw [L2.inner_def]
  have : ∫ x, ⟪(replDiff P k w) x, (replDiff P k v) x⟫_ℝ ∂((dataLaw P N).prod (dataLaw P N))
      = ∫ x, jointDiff {k} w x * jointDiff {k} v x ∂((dataLaw P N).prod (dataLaw P N)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_replDiff P k w, coeFn_replDiff P k v] with x h1 h2
    rw [inner_real_eq, h1, h2]
  rw [this, integral_jointDiff_mul P (Lp.memLp w) (Lp.memLp v) k]

/-- The Dirichlet form `B(w, v) = ½ ∑_k ⟪A_k w, A_k v⟫ = E[(𝓛 w) v]`. -/
def dirForm (w v : Lp ℝ 2 (dataLaw P N)) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin N, ⟪replDiff P k w, replDiff P k v⟫_ℝ

lemma dirForm_eq (w v : Lp ℝ 2 (dataLaw P N)) :
    dirForm P w v = ∫ s, lap P w s * v s ∂(dataLaw P N) := by
  rw [integral_lap_mul P (Lp.memLp w) (Lp.memLp v), dirForm]
  simp_rw [inner_replDiff]
  rw [← mul_sum]; ring

lemma dirForm_add_smul (w v : Lp ℝ 2 (dataLaw P N)) (α : ℝ) :
    dirForm P (w + α • v) (w + α • v)
      = dirForm P w w + 2 * α * dirForm P w v + α ^ 2 * dirForm P v v := by
  simp only [dirForm, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm (replDiff P _ v) (replDiff P _ w), RCLike.conj_to_real]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma dirForm_smul (w : Lp ℝ 2 (dataLaw P N)) (α : ℝ) :
    dirForm P (α • w) (α • w) = α ^ 2 * dirForm P w w := by
  have := dirForm_add_smul P 0 w α
  simp only [zero_add, dirForm, map_zero, inner_zero_left, inner_zero_right, sum_const_zero,
    mul_zero] at this
  unfold dirForm
  linarith [this]

omit [MeasurableSpace 𝒵] in
lemma real_inner_mid {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
    ⟪(1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x + y)⟫_ℝ
      = ⟪x, x⟫_ℝ / 2 + ⟪y, y⟫_ℝ / 2 - ⟪x - y, x - y⟫_ℝ / 4 := by
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm y x]
  ring

lemma dirForm_midpoint (v w : Lp ℝ 2 (dataLaw P N)) :
    dirForm P ((1 / 2 : ℝ) • (v + w)) ((1 / 2 : ℝ) • (v + w))
      = dirForm P v v / 2 + dirForm P w w / 2 - dirForm P (v - w) (v - w) / 4 := by
  unfold dirForm
  simp only [map_smul, map_add, map_sub, real_inner_mid]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div]
  ring

lemma continuous_dirForm_self : Continuous fun w : Lp ℝ 2 (dataLaw P N) => dirForm P w w := by
  have : (fun w : Lp ℝ 2 (dataLaw P N) => dirForm P w w)
      = fun w => (1 / 2 : ℝ) * ∑ k : Fin N, ⟪replDiff P k w, replDiff P k w⟫_ℝ := rfl
  rw [this]
  exact continuous_const.mul (continuous_finsetSum univ fun k _ =>
    Continuous.inner (𝕜 := ℝ) (replDiff P k).continuous (replDiff P k).continuous)

lemma dirForm_self_nonneg (w : Lp ℝ 2 (dataLaw P N)) : 0 ≤ dirForm P w w := by
  unfold dirForm
  exact mul_nonneg (by norm_num) (sum_nonneg fun k _ => real_inner_self_nonneg)

/-- `‖w‖² = E w²` in `L²`. -/
lemma L2_norm_sq_eq (w : Lp ℝ 2 (dataLaw P N)) :
    ‖w‖ ^ 2 = ∫ s, w s ^ 2 ∂(dataLaw P N) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
    dsimp only; rw [inner_real_eq]; ring)

/-- `E|g| ≤ ‖g‖_{L²}` on a probability space. -/
lemma integral_abs_le_L2_norm (w : Lp ℝ 2 (dataLaw P N)) :
    ∫ s, |w s| ∂(dataLaw P N) ≤ ‖w‖ := by
  have hw := Lp.memLp w
  have h1 : Integrable (fun s => |w s|) (dataLaw P N) := (hw.integrable (by norm_num)).abs
  have h2 : Integrable (fun s => |w s| ^ 2) (dataLaw P N) := by
    simpa [sq_abs] using integrable_norm_sq_of_memLp hw
  have h3 := sq_integral_le_integral_sq' h1 h2
  simp only [sq_abs] at h3
  rw [← L2_norm_sq_eq] at h3
  exact (pow_le_pow_iff_left₀ (integral_nonneg fun s => abs_nonneg _) (norm_nonneg w)
    two_ne_zero).mp h3

/-- The `L¹` norm `w ↦ E|w|` is `1`-Lipschitz on `L²`. -/
lemma lipschitz_L1 : LipschitzWith 1 fun w : Lp ℝ 2 (dataLaw P N) => ∫ s, |w s| ∂(dataLaw P N) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hv := (Lp.memLp v).integrable (by norm_num)
  have hw := (Lp.memLp w).integrable (by norm_num)
  have hsub : ∫ s, |(v - w) s| ∂(dataLaw P N) = ∫ s, |v s - w s| ∂(dataLaw P N) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v w] with s hs
    rw [hs, Pi.sub_apply]
  have hle := integral_abs_le_L2_norm P (v - w)
  rw [hsub] at hle
  rw [← integral_sub hv.abs hw.abs]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hv.abs.sub hw.abs).abs (hv.sub hw).abs fun s => abs_abs_sub_abs_le _ _).trans ?_
  exact hle

omit [MeasurableSpace 𝒵] in
lemma mul_sub_mul_sub_nonneg {a b c d : ℝ} (h1 : a * c = |a|) (h2 : b * d = |b|)
    (h3 : a * d ≤ |a|) (h4 : b * c ≤ |b|) : 0 ≤ (a - b) * (c - d) := by
  have : (a - b) * (c - d) = a * c - a * d - b * c + b * d := by ring
  rw [this]; linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 4** (variational decomposition, real-valued). -/
theorem variational_decomposition {f : (Fin N → 𝒵) → ℝ} (hf : MemLp f 2 (dataLaw P N))
    {t : ℝ} (ht : ∫ s, |f s| ∂(dataLaw P N) < t) :
    ∃ u : (Fin N → 𝒵) → ℝ, StronglyMeasurable u ∧ MemLp u 2 (dataLaw P N) ∧
      t * (dataLaw P N).real {s | u s ≠ 0} ≤ ∫ s, |f s| ∂(dataLaw P N) ∧
      ∫ s, (f s - lap P u s) ^ 2 ∂(dataLaw P N) ≤ t * ∫ s, |f s| ∂(dataLaw P N) := by
  set ν := dataLaw P N with hν
  set mf := ∫ s, |f s| ∂ν with hmf
  have hfi : Integrable f ν := hf.integrable (by norm_num)
  have hmf0 : 0 ≤ mf := integral_nonneg fun s => abs_nonneg _
  have ht0 : 0 < t := lt_of_le_of_lt hmf0 ht
  set Fl : Lp ℝ 2 ν := hf.toLp f with hFl
  set one : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) with hone
  set m : Lp ℝ 2 ν →L[ℝ] ℝ := innerSL ℝ one with hm
  set N1 : Lp ℝ 2 ν → ℝ := fun w => ∫ s, |w s| ∂ν with hN1
  set Φ : Lp ℝ 2 ν → ℝ := fun w => (1 / 2 : ℝ) * dirForm P w w + t * N1 w - ⟪Fl, w⟫_ℝ with hΦ
  -- basic identities
  have hFl_inner : ∀ g : Lp ℝ 2 ν, ⟪Fl, g⟫_ℝ = ∫ s, f s * g s ∂ν := by
    intro g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with s hs
    rw [inner_real_eq, hs]
  have hm_apply : ∀ g : Lp ℝ 2 ν, m g = ∫ s, g s ∂ν := by
    intro g
    rw [hm, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := ν)] with s hs
    rw [inner_real_eq, hs, one_mul]
  have hone_norm : ‖one‖ ^ 2 = 1 := by
    rw [L2_norm_sq_eq]
    have : ∫ s, (one s) ^ 2 ∂ν = ∫ s, (1 : ℝ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := ν)] with s hs
      rw [hs]; norm_num
    rw [this]; simp
  have hm_one : m one = 1 := by
    rw [hm, innerSL_apply_apply, real_inner_self_eq_norm_sq, hone_norm]
  have hvar : ∀ w : Lp ℝ 2 ν, ‖w‖ ^ 2 - (m w) ^ 2 ≤ dirForm P w w := by
    intro w
    rw [dirForm_eq, L2_norm_sq_eq, hm_apply]
    exact integral_mul_lap_self_ge P (Lp.memLp w)
  have hN1_ge : ∀ w : Lp ℝ 2 ν, |m w| ≤ N1 w := by
    intro w; rw [hm_apply]; exact abs_integral_le_integral_abs
  set fbar := ∫ s, f s ∂ν with hfbar
  have hfbar : |fbar| ≤ mf := abs_integral_le_integral_abs
  have hFl_one : ⟪Fl, one⟫_ℝ = fbar := by
    rw [hFl_inner]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := ν)] with s hs
    rw [hs, mul_one]
  -- decomposition of `w` into mean and fluctuation
  have hdec : ∀ w : Lp ℝ 2 ν, ‖w - m w • one‖ ^ 2 = ‖w‖ ^ 2 - (m w) ^ 2 := by
    intro w
    have hmw : ⟪w, one⟫_ℝ = m w := by rw [hm, innerSL_apply_apply, real_inner_comm]
    rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
      hone_norm, hmw]
    ring
  have hlower : ∀ w : Lp ℝ 2 ν, -(1 / 2) * ‖Fl‖ ^ 2 + (t - |fbar|) * |m w| ≤ Φ w := by
    intro w
    have e1 : ⟪Fl, w⟫_ℝ = ⟪Fl, w - m w • one⟫_ℝ + m w * fbar := by
      rw [inner_sub_right, real_inner_smul_right, hFl_one]; ring
    have e2 : ⟪Fl, w - m w • one⟫_ℝ ≤ ‖Fl‖ * ‖w - m w • one‖ := real_inner_le_norm _ _
    have e3 := hvar w
    have e4 := hN1_ge w
    have e5 : m w * fbar ≤ |m w| * |fbar| := by rw [← abs_mul]; exact le_abs_self _
    rw [← hdec w] at e3
    simp only [hΦ]
    nlinarith [sq_nonneg (‖w - m w • one‖ - ‖Fl‖), norm_nonneg (w - m w • one), norm_nonneg Fl,
      abs_nonneg (m w)]
  have htf : 0 < t - |fbar| := by linarith
  -- continuity
  have hΦc : Continuous Φ := by
    refine ((continuous_const.mul (continuous_dirForm_self P)).add
      (continuous_const.mul (lipschitz_L1 P).continuous)).sub ?_
    exact continuous_const.inner continuous_id
  -- convexity of `N1`
  have hN1_mid : ∀ v w : Lp ℝ 2 ν, N1 ((1 / 2 : ℝ) • (v + w)) ≤ N1 v / 2 + N1 w / 2 := by
    intro v w
    have hv := (Lp.memLp v).integrable (by norm_num)
    have hw := (Lp.memLp w).integrable (by norm_num)
    have e : N1 ((1 / 2 : ℝ) • (v + w)) = ∫ s, |(1 / 2 : ℝ) * (v s + w s)| ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (v + w), Lp.coeFn_add v w] with s h1 h2
      rw [h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul]
    rw [e]
    calc ∫ s, |(1 / 2 : ℝ) * (v s + w s)| ∂ν ≤ ∫ s, (|v s| / 2 + |w s| / 2) ∂ν := by
          refine integral_mono ((hv.add hw).const_mul _).abs
            ((hv.abs.div_const _).add (hw.abs.div_const _)) fun s => ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have := abs_add_le (v s) (w s); linarith
      _ = N1 v / 2 + N1 w / 2 := by
          rw [integral_add (hv.abs.div_const _) (hw.abs.div_const _), integral_div, integral_div]
  have hmid : ∀ v w : Lp ℝ 2 ν, (1 / 8 : ℝ) * (‖v - w‖ ^ 2 - (m (v - w)) ^ 2)
      ≤ (Φ v + Φ w) / 2 - Φ ((1 / 2 : ℝ) • (v + w)) := by
    intro v w
    have e1 := dirForm_midpoint P v w
    have e2 := hvar (v - w)
    have e3 := hN1_mid v w
    have e4 : ⟪Fl, (1 / 2 : ℝ) • (v + w)⟫_ℝ = ⟪Fl, v⟫_ℝ / 2 + ⟪Fl, w⟫_ℝ / 2 := by
      rw [real_inner_smul_right, inner_add_right]; ring
    simp only [hΦ]
    rw [e1, e4]
    nlinarith
  obtain ⟨w0, hw0⟩ := exists_minimizer Φ hΦc m (-(1 / 2) * ‖Fl‖ ^ 2) (1 / (t - |fbar|))
    ((1 / 2) * ‖Fl‖ ^ 2 / (t - |fbar|)) (1 / 8) (by norm_num)
    (fun w => by
      have := hlower w
      have : 0 ≤ (t - |fbar|) * |m w| := mul_nonneg htf.le (abs_nonneg _)
      linarith)
    (fun w => by
      have h := hlower w
      have e : 1 / (t - |fbar|) * Φ w + (1 / 2) * ‖Fl‖ ^ 2 / (t - |fbar|)
          = (Φ w + (1 / 2) * ‖Fl‖ ^ 2) / (t - |fbar|) := by field_simp
      rw [e, le_div_iff₀ htf]
      linarith [mul_comm (t - |fbar|) |m w|])
    hmid
  -- first-order conditions
  set u : (Fin N → 𝒵) → ℝ := (w0 : (Fin N → 𝒵) → ℝ) with hu
  have hum : MemLp u 2 ν := Lp.memLp w0
  have hN1_add : ∀ v : Lp ℝ 2 ν, ∀ α : ℝ, 0 ≤ α → N1 (w0 + α • v) ≤ N1 w0 + α * N1 v := by
    intro v α hα
    have hv := (Lp.memLp v).integrable (by norm_num)
    have hw := (Lp.memLp w0).integrable (by norm_num)
    have e : N1 (w0 + α • v) = ∫ s, |w0 s + α * v s| ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add w0 (α • v), Lp.coeFn_smul α v] with s h1 h2
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    rw [e]
    calc ∫ s, |w0 s + α * v s| ∂ν ≤ ∫ s, (|w0 s| + α * |v s|) ∂ν := by
          refine integral_mono (hw.add (hv.const_mul α)).abs (hw.abs.add (hv.abs.const_mul α))
            fun s => ?_
          have := abs_add_le (w0 s) (α * v s)
          rw [abs_mul, abs_of_nonneg hα] at this; exact this
      _ = N1 w0 + α * N1 v := by rw [integral_add hw.abs (hv.abs.const_mul α), integral_const_mul]
  have hD1 : ∀ v : Lp ℝ 2 ν, ⟪Fl, v⟫_ℝ - dirForm P w0 v ≤ t * N1 v := by
    intro v
    have key : ∀ α : ℝ, 0 < α → α < 1 →
        0 ≤ α * (dirForm P w0 v + t * N1 v - ⟪Fl, v⟫_ℝ) + α ^ 2 * ((1 / 2) * dirForm P v v) := by
      intro α hα _
      have h1 := hw0 (w0 + α • v)
      have h2 := hN1_add v α hα.le
      have h3 := dirForm_add_smul P w0 v α
      have h4 : ⟪Fl, w0 + α • v⟫_ℝ = ⟪Fl, w0⟫_ℝ + α * ⟪Fl, v⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right]
      simp only [hΦ] at h1
      rw [h3, h4] at h1
      nlinarith
    have := nonneg_of_forall_small key
    linarith
  have hD2 : t * N1 w0 ≤ ⟪Fl, w0⟫_ℝ - dirForm P w0 w0 := by
    have key : ∀ α : ℝ, 0 < α → α < 1 →
        0 ≤ α * (⟪Fl, w0⟫_ℝ - dirForm P w0 w0 - t * N1 w0)
          + α ^ 2 * ((1 / 2) * dirForm P w0 w0) := by
      intro α hα hα1
      have h1 := hw0 ((1 - α) • w0)
      have h2 := dirForm_smul P w0 (1 - α)
      have h3 : N1 ((1 - α) • w0) = (1 - α) * N1 w0 := by
        have e : N1 ((1 - α) • w0) = ∫ s, |(1 - α) * w0 s| ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul (1 - α) w0] with s h
          rw [h, Pi.smul_apply, smul_eq_mul]
        rw [e]
        simp_rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - α)]
        rw [integral_const_mul]
      have h4 : ⟪Fl, (1 - α) • w0⟫_ℝ = (1 - α) * ⟪Fl, w0⟫_ℝ := real_inner_smul_right _ _ _
      simp only [hΦ] at h1
      rw [h2, h3, h4] at h1
      nlinarith
    have := nonneg_of_forall_small key
    linarith
  -- translation to functions
  set ψ : (Fin N → 𝒵) → ℝ := fun s => f s - lap P u s with hψ
  have hψm : MemLp ψ 2 ν := hf.sub (memLp_lap P hum)
  have hψi : Integrable ψ ν := hψm.integrable (by norm_num)
  have hui : Integrable u ν := hum.integrable (by norm_num)
  have hP1 : ∀ g : (Fin N → 𝒵) → ℝ, MemLp g 2 ν → ∫ s, ψ s * g s ∂ν ≤ t * ∫ s, |g s| ∂ν := by
    intro g hg
    have h := hD1 (hg.toLp g)
    rw [hFl_inner, dirForm_eq] at h
    have e1 : ∫ s, f s * (hg.toLp g) s ∂ν = ∫ s, f s * g s ∂ν :=
      integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with s hs; rw [hs])
    have e2 : ∫ s, lap P u s * (hg.toLp g) s ∂ν = ∫ s, lap P u s * g s ∂ν :=
      integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with s hs; rw [hs])
    have e3 : N1 (hg.toLp g) = ∫ s, |g s| ∂ν :=
      integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with s hs; rw [hs])
    rw [e1, e2, e3] at h
    have i1 : Integrable (fun s => f s * g s) ν := hf.integrable_mul hg
    have i2 : Integrable (fun s => lap P u s * g s) ν := (memLp_lap P hum).integrable_mul hg
    have : ∫ s, ψ s * g s ∂ν = ∫ s, f s * g s ∂ν - ∫ s, lap P u s * g s ∂ν := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [hψ]; ring)
    rw [this]; exact h
  have hP2 : t * ∫ s, |u s| ∂ν ≤ ∫ s, ψ s * u s ∂ν := by
    have h := hD2
    rw [hFl_inner, dirForm_eq] at h
    have i1 : Integrable (fun s => f s * u s) ν := hf.integrable_mul hum
    have i2 : Integrable (fun s => lap P u s * u s) ν := (memLp_lap P hum).integrable_mul hum
    have : ∫ s, ψ s * u s ∂ν = ∫ s, f s * u s ∂ν - ∫ s, lap P u s * u s ∂ν := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [hψ]; ring)
    rw [this]; exact h
  -- (P3) `|ψ| ≤ t` a.e.
  have hψ_ae : AEMeasurable ψ ν := hψm.aestronglyMeasurable.aemeasurable
  set φ1 : ℝ → ℝ := fun y => if t < |y| then (if 0 ≤ y then 1 else -1) else 0 with hφ1
  have hφ1m : Measurable φ1 :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const) measurable_const
  have hg1 : MemLp (fun s => φ1 (ψ s)) 2 ν := by
    refine MemLp.of_bound (hφ1m.comp_aemeasurable hψ_ae).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [hφ1, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hP3 : ∀ᵐ s ∂ν, |ψ s| ≤ t := by
    have h := hP1 _ hg1
    have hpt : ∀ s, ψ s * φ1 (ψ s) - t * |φ1 (ψ s)| = max (|ψ s| - t) 0 := by
      intro s
      simp only [hφ1]
      split_ifs with h1 h2
      · have e := abs_of_nonneg h2
        rw [e, max_eq_left (by linarith)]; simp
      · have e := abs_of_neg (not_le.mp h2)
        rw [e, max_eq_left (by linarith)]; simp
      · rw [max_eq_right (by linarith [not_lt.mp h1])]; simp
    have hint : Integrable (fun s => max (|ψ s| - t) 0) ν := by
      refine (hψi.abs.sub (integrable_const t)).pos_part.congr ?_
      exact Filter.Eventually.of_forall fun s => rfl
    have hzero : ∫ s, max (|ψ s| - t) 0 ∂ν ≤ 0 := by
      have e : ∫ s, max (|ψ s| - t) 0 ∂ν
          = ∫ s, ψ s * φ1 (ψ s) ∂ν - t * ∫ s, |φ1 (ψ s)| ∂ν := by
        have i1 : Integrable (fun s => ψ s * φ1 (ψ s)) ν := hψm.integrable_mul hg1
        have i2 : Integrable (fun s => t * |φ1 (ψ s)|) ν :=
          (hg1.integrable (by norm_num)).abs.const_mul t
        rw [← integral_const_mul, ← integral_sub i1 i2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun s => (hpt s).symm)
      rw [e]; linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun s => le_max_right _ _) hint).mp
      (le_antisymm hzero (integral_nonneg fun s => le_max_right _ _))
    filter_upwards [hae] with s hs
    have : max (|ψ s| - t) 0 = 0 := hs
    have := le_max_left (|ψ s| - t) 0
    linarith
  -- (P4) `ψ u = t |u|` a.e.
  have hP4 : ∀ᵐ s ∂ν, ψ s * u s = t * |u s| := by
    have hnn : ∀ᵐ s ∂ν, 0 ≤ t * |u s| - ψ s * u s := by
      filter_upwards [hP3] with s hs
      have : ψ s * u s ≤ |ψ s| * |u s| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (u s)]
    have i1 : Integrable (fun s => t * |u s|) ν := hui.abs.const_mul t
    have i2 : Integrable (fun s => ψ s * u s) ν := hψm.integrable_mul hum
    have hint : Integrable (fun s => t * |u s| - ψ s * u s) ν := i1.sub i2
    have hle : ∫ s, (t * |u s| - ψ s * u s) ∂ν ≤ 0 := by
      rw [integral_sub i1 i2, integral_const_mul]
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm hle (integral_nonneg_of_ae hnn))
    filter_upwards [hae] with s hs
    have : t * |u s| - ψ s * u s = 0 := hs
    linarith
  -- (P5) `E|ψ| ≤ E|f|`
  set φ2 : ℝ → ℝ := fun y => if 0 ≤ y then 1 else -1 with hφ2
  have hφ2m : Measurable φ2 :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  set g2 : (Fin N → 𝒵) → ℝ := fun s => φ2 (ψ s) with hg2
  have hg2b : ∀ s, |g2 s| ≤ 1 := fun s => by simp only [hg2, hφ2]; split_ifs <;> norm_num
  have hg2m : MemLp g2 2 ν :=
    MemLp.of_bound (hφ2m.comp_aemeasurable hψ_ae).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hg2b s)
  have hug : ∀ᵐ s ∂ν, u s * g2 s = |u s| := by
    filter_upwards [hP3, hP4] with s h3 h4
    simp only [hg2, hφ2]
    rcases lt_trichotomy (u s) 0 with hneg | hzero | hpos
    · have : ψ s = -t := by
        have : ψ s * u s = -t * u s := by rw [h4, abs_of_neg hneg]; ring
        exact mul_right_cancel₀ hneg.ne this
      rw [if_neg (by rw [this]; exact not_le.mpr (by linarith)), abs_of_neg hneg]; ring
    · rw [hzero]; simp
    · have : ψ s = t := by
        have : ψ s * u s = t * u s := by rw [h4, abs_of_pos hpos]
        exact mul_right_cancel₀ hpos.ne' this
      rw [if_pos (by rw [this]; exact ht0.le), abs_of_pos hpos]; ring
  have hlap_nonneg : 0 ≤ ∫ s, lap P u s * g2 s ∂ν := by
    rw [integral_lap_mul P hum hg2m]
    refine sum_nonneg fun k _ => ?_
    have h := integral_jointDiff_mul P hum hg2m k
    have hpos : 0 ≤ ∫ x, jointDiff {k} u x * jointDiff {k} g2 x ∂(ν.prod ν) := by
      refine integral_nonneg_of_ae ?_
      have ha := (mp_pw P ∅).quasiMeasurePreserving.ae hug
      have hb := (mp_pw P {k}).quasiMeasurePreserving.ae hug
      filter_upwards [ha, hb] with x hxa hxb
      rw [jointDiff_singleton', jointDiff_singleton']
      have b1 := hg2b (pw ∅ x.2 x.1)
      have b2 := hg2b (pw {k} x.2 x.1)
      have c1 : u (pw ∅ x.2 x.1) * g2 (pw {k} x.2 x.1) ≤ |u (pw ∅ x.2 x.1)| := by
        calc _ ≤ |u (pw ∅ x.2 x.1) * g2 (pw {k} x.2 x.1)| := le_abs_self _
          _ = |u (pw ∅ x.2 x.1)| * |g2 (pw {k} x.2 x.1)| := abs_mul _ _
          _ ≤ |u (pw ∅ x.2 x.1)| * 1 := mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
          _ = _ := mul_one _
      have c2 : u (pw {k} x.2 x.1) * g2 (pw ∅ x.2 x.1) ≤ |u (pw {k} x.2 x.1)| := by
        calc _ ≤ |u (pw {k} x.2 x.1) * g2 (pw ∅ x.2 x.1)| := le_abs_self _
          _ = |u (pw {k} x.2 x.1)| * |g2 (pw ∅ x.2 x.1)| := abs_mul _ _
          _ ≤ |u (pw {k} x.2 x.1)| * 1 := mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
          _ = _ := mul_one _
      exact mul_sub_mul_sub_nonneg hxa hxb c1 c2
    linarith
  have hP5 : ∫ s, |ψ s| ∂ν ≤ mf := by
    have i1 : Integrable (fun s => f s * g2 s) ν := hf.integrable_mul hg2m
    have i2 : Integrable (fun s => lap P u s * g2 s) ν := (memLp_lap P hum).integrable_mul hg2m
    have e1 : ∫ s, |ψ s| ∂ν = ∫ s, f s * g2 s ∂ν - ∫ s, lap P u s * g2 s ∂ν := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [hg2, hφ2, hψ]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have e2 : ∫ s, f s * g2 s ∂ν ≤ mf := by
      refine (integral_mono (hf.integrable_mul hg2m) hfi.abs fun s => ?_)
      calc f s * g2 s ≤ |f s * g2 s| := le_abs_self _
        _ = |f s| * |g2 s| := abs_mul _ _
        _ ≤ |f s| * 1 := mul_le_mul_of_nonneg_left (hg2b s) (abs_nonneg _)
        _ = |f s| := mul_one _
    linarith
  -- conclusions
  refine ⟨u, Lp.stronglyMeasurable w0, hum, ?_, ?_⟩
  · have hS : MeasurableSet {s | u s ≠ 0} :=
      ((Lp.stronglyMeasurable w0).measurable (measurableSet_singleton 0)).compl
    have hind : ∀ᵐ s ∂ν, Set.indicator {s | u s ≠ 0} (fun _ => t) s ≤ |ψ s| := by
      filter_upwards [hP3, hP4] with s h3 h4
      by_cases hs : u s ≠ 0
      · rw [Set.indicator_of_mem hs]
        have : |ψ s| * |u s| = t * |u s| := by
          rw [← abs_mul, h4, abs_mul, abs_of_pos ht0, abs_abs]
        have hu0 : 0 < |u s| := abs_pos.mpr hs
        exact le_of_eq (mul_right_cancel₀ hu0.ne' this).symm
      · rw [Set.indicator_of_notMem hs]; exact abs_nonneg _
    have := integral_mono_ae ((integrable_const t).indicator hS) hψi.abs hind
    rw [integral_indicator_const t hS, smul_eq_mul] at this
    linarith [mul_comm t (ν.real {s | u s ≠ 0})]
  · have hsq : ∀ᵐ s ∂ν, ψ s ^ 2 ≤ t * |ψ s| := by
      filter_upwards [hP3] with s hs
      have e := sq_abs (ψ s)
      nlinarith [abs_nonneg (ψ s)]
    have h1 := integral_mono_ae hψm.integrable_sq (hψi.abs.const_mul t) hsq
    rw [integral_const_mul] at h1
    calc ∫ s, (f s - lap P u s) ^ 2 ∂ν = ∫ s, ψ s ^ 2 ∂ν := rfl
      _ ≤ t * ∫ s, |ψ s| ∂ν := h1
      _ ≤ t * mf := mul_le_mul_of_nonneg_left hP5 ht0.le

end

end EMA
