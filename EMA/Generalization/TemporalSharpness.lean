/-
Sharpness of the second-moment bound of `thm:sample_propagation` ("with a sharp constant").

The paper's witness: `B_t = r I`, `ζ_t = (ζ/N) u` with `‖u‖ = 1`, and independent centred `η_t` with
`E‖η_t‖² = v/N`. Here `η_t = √(v/N) ε_t u` for `t < T` (and `0` afterwards), with i.i.d. standard
Gaussian `ε_t` on `gaussProd T`, and the natural filtration `𝒢_t = σ(ε_s : s < t)`. The witness
satisfies every hypothesis of `EMA.temporal_stability` and attains its bound with equality.
-/
import EMA.Generalization.TemporalStability
import EMA.Auxiliary.GaussianModel

namespace EMA

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- Natural filtration of the coordinates: `𝒢_t = σ(ω_s : s < t)`. -/
def coordFiltration (T : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → ℝ)) where
  seq t := ⨆ i ∈ {i : Fin T | (i : ℕ) < t},
    MeasurableSpace.comap (fun ω : Fin T → ℝ => ω i) inferInstance
  mono' s t hst := biSup_mono fun i (hi : (i : ℕ) < s) => (lt_of_lt_of_le hi hst : (i : ℕ) < t)
  le' t := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma comap_coord_le (T : ℕ) {t : ℕ} (k : Fin T) (hk : (k : ℕ) < t) :
    MeasurableSpace.comap (fun ω : Fin T → ℝ => ω k) inferInstance ≤ coordFiltration T t :=
  le_biSup (fun i => MeasurableSpace.comap (fun ω : Fin T → ℝ => ω i) inferInstance)
    (show k ∈ {i : Fin T | (i : ℕ) < t} from hk)

lemma indep_coord_past (T : ℕ) (k : Fin T) :
    Indep (⨆ i ∈ ({k} : Set (Fin T)),
        MeasurableSpace.comap (fun ω : Fin T → ℝ => ω i) inferInstance)
      (coordFiltration T k) (gaussProd T) := by
  have hiid : iIndepFun (fun i (ω : Fin T → ℝ) => ω i) (gaussProd T) := by
    have := iIndepFun_pi (μ := fun _ : Fin T => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => aemeasurable_id)
    exact this
  have hind := (iIndepFun_iff_iIndep (fun _ => inferInstance) _ _).mp hiid
  refine indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind ?_
  rw [Set.disjoint_singleton_left]
  simp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

lemma propg_smul_id (r : ℝ) {s t : ℕ} (h : s < t) :
    propg (fun _ => r • ContinuousLinearMap.id ℝ W) s t = r ^ (t - 1 - s) • ContinuousLinearMap.id ℝ W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction k with
  | zero => rw [show s + 0 + 1 = s + 1 by rfl, propg_succ_self]; simp
  | succ k ih =>
    rw [show s + (k + 1) + 1 = (s + k + 1) + 1 by ring, propg_succ_of_lt _ (by omega), ih (by omega)]
    ext x
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_smul]
    rw [show s + k + 1 + 1 - 1 - s = (s + k + 1 - 1 - s) + 1 by omega, pow_succ']

lemma responseOp_smul_id (β r : ℝ) {T s : ℕ} (hs : s < T) :
    responseOp β (fun _ => r • ContinuousLinearMap.id ℝ W) T s
      = responseKernel β r (T - 1 - s) • ContinuousLinearMap.id ℝ W := by
  rw [responseOp, ← responseKernel_eq_Ioc β r hs, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  rw [propg_smul_id r (mem_Ioc.mp ht).1, smul_smul]

/-- **Sharpness in `thm:sample_propagation`** ("with a sharp constant"). For every unit vector `u`,
`0 ≤ β ≤ 1`, `0 ≤ r < 1`, `ζ, v ≥ 0`, `N` and `T`, the paper's witness (`B_t = rI`,
`ζ_t = (ζ/N)u`, independent centred Gaussian `η_t = √(v/N) ε_t u`, natural filtration) satisfies
all hypotheses of `EMA.temporal_stability` and attains its bound with equality. -/
theorem temporal_stability_sharp {u : W} (hu : ‖u‖ = 1) {β r ζ v : ℝ} (_hβ0 : 0 ≤ β)
    (_hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (_hr1 : r < 1) (_hζ : 0 ≤ ζ) (hv : 0 ≤ v) (N T : ℕ) :
    ∃ (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → ℝ)))
      (B : ℕ → W →L[ℝ] W) (d ζv η : ℕ → (Fin T → ℝ) → W),
      (∀ t, ‖B t‖ ≤ r) ∧ (∀ ω, d 0 ω = 0) ∧
      (∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω) ∧
      (∀ t, StronglyMeasurable[𝒢 0] (ζv t)) ∧ (∀ t, ∀ᵐ ω ∂gaussProd T, ‖ζv t ω‖ ≤ ζ / N) ∧
      (∀ t, StronglyMeasurable[𝒢 (t + 1)] (η t)) ∧ (∀ t, MemLp (η t) 2 (gaussProd T)) ∧
      (∀ t, (gaussProd T)[η t | 𝒢 t] =ᵐ[gaussProd T] 0) ∧
      (∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂gaussProd T ≤ v / N) ∧
      ∫ ω, ‖ema β (fun t => d t ω) T‖ ^ 2 ∂gaussProd T
        = ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2
          + v / N * ∑ k ∈ range T, responseKernel β r k ^ 2 := by
  set μ := gaussProd T
  set c := √(v / N) with hc
  have hvN : 0 ≤ v / N := div_nonneg hv (Nat.cast_nonneg N)
  set B : ℕ → W →L[ℝ] W := fun _ => r • ContinuousLinearMap.id ℝ W with hB
  set ζv : ℕ → (Fin T → ℝ) → W := fun _ _ => (ζ / N) • u with hζv
  set η : ℕ → (Fin T → ℝ) → W := fun t ω =>
    if h : t < T then (c * ω ⟨t, h⟩) • u else 0 with hη
  set d : ℕ → (Fin T → ℝ) → W := fun t ω =>
    Nat.rec 0 (fun s ds => B s ds + ζv s ω + η s ω) t with hd
  have hd0 : ∀ ω, d 0 ω = 0 := fun ω => rfl
  have hdrec : ∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω := fun t ω => rfl
  -- the noise as a continuous linear image of a coordinate
  have hηk : ∀ (k : Fin T), η k = fun ω => ContinuousLinearMap.toSpanSingleton ℝ u (c * ω k) := by
    intro k; funext ω
    simp [hη, k.isLt, ContinuousLinearMap.toSpanSingleton_apply]
  have hηbig : ∀ t, T ≤ t → η t = fun _ => 0 := by
    intro t ht; funext ω; simp [hη, not_lt.mpr ht]
  -- strong measurability of `c ω_k` for the coordinate σ-algebra
  have hcoord : ∀ k : Fin T, StronglyMeasurable[MeasurableSpace.comap (fun ω : Fin T → ℝ => ω k)
      inferInstance] (fun ω : Fin T → ℝ => ContinuousLinearMap.toSpanSingleton ℝ u (c * ω k)) := by
    intro k
    have hm : Measurable[MeasurableSpace.comap (fun ω : Fin T → ℝ => ω k) inferInstance]
        (fun ω : Fin T → ℝ => c * ω k) :=
      (comap_measurable (fun ω : Fin T → ℝ => ω k)).const_mul c
    exact (ContinuousLinearMap.toSpanSingleton ℝ u).continuous.comp_stronglyMeasurable
      hm.stronglyMeasurable
  have hηm : ∀ t, StronglyMeasurable[coordFiltration T (t + 1)] (η t) := by
    intro t
    by_cases ht : t < T
    · have := hηk ⟨t, ht⟩
      simp only at this
      rw [this]
      exact (hcoord ⟨t, ht⟩).mono (comap_coord_le T ⟨t, ht⟩ (Nat.lt_succ_self t))
    · rw [hηbig t (not_lt.mp ht)]; exact stronglyMeasurable_const
  have hηL : ∀ t, MemLp (η t) 2 μ := by
    intro t
    by_cases ht : t < T
    · have := hηk ⟨t, ht⟩
      simp only at this
      rw [this]
      exact ((memLp_coord ⟨t, ht⟩ 2 (by simp)).const_mul c).continuousLinearMap_comp _
    · rw [hηbig t (not_lt.mp ht)]; exact MemLp.zero'
  have hηint : ∀ t, ∫ ω, η t ω ∂μ = 0 := by
    intro t
    by_cases ht : t < T
    · have := hηk ⟨t, ht⟩
      simp only at this
      rw [this]
      simp only [ContinuousLinearMap.toSpanSingleton_apply]
      rw [integral_smul_const, integral_const_mul, integral_coord, mul_zero, zero_smul]
    · rw [hηbig t (not_lt.mp ht)]; simp
  have hmart : ∀ t, μ[η t | coordFiltration T t] =ᵐ[μ] 0 := by
    intro t
    by_cases ht : t < T
    · set k : Fin T := ⟨t, ht⟩
      have hle₁ : (⨆ i ∈ ({k} : Set (Fin T)),
          MeasurableSpace.comap (fun ω : Fin T → ℝ => ω i) inferInstance)
          ≤ (inferInstance : MeasurableSpace (Fin T → ℝ)) :=
        iSup₂_le fun i _ => (measurable_pi_apply i).comap_le
      have hsm : StronglyMeasurable[⨆ i ∈ ({k} : Set (Fin T)),
          MeasurableSpace.comap (fun ω : Fin T → ℝ => ω i) inferInstance] (η t) := by
        have := hηk k
        simp only [k] at this
        rw [this]
        exact (hcoord k).mono (le_biSup (fun i => MeasurableSpace.comap
          (fun ω : Fin T → ℝ => ω i) inferInstance) (Set.mem_singleton k))
      have h := condExp_indep_eq hle₁ ((coordFiltration T).le t) hsm (indep_coord_past T k)
      rw [hηint] at h
      exact h
    · rw [hηbig t (not_lt.mp ht), show (fun _ : Fin T → ℝ => (0 : W)) = 0 from rfl, condExp_zero]
  have hηvar : ∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂μ ≤ v / N := by
    intro t
    by_cases ht : t < T
    · have := hηk ⟨t, ht⟩
      simp only at this
      rw [this]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, hu, mul_one,
        Real.norm_eq_abs, sq_abs, mul_pow, hc, Real.sq_sqrt hvN]
      rw [integral_const_mul, integral_coord_sq, mul_one]
    · rw [hηbig t (not_lt.mp ht)]; simpa using hvN
  have hBn : ∀ t, ‖B t‖ ≤ r := fun t => by
    simp only [hB]
    calc ‖r • ContinuousLinearMap.id ℝ W‖ ≤ ‖r‖ * ‖ContinuousLinearMap.id ℝ W‖ :=
          ContinuousLinearMap.opNorm_smul_le r _
      _ ≤ ‖r‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = r := by rw [Real.norm_eq_abs, abs_of_nonneg hr0, mul_one]
  refine ⟨coordFiltration T, B, d, ζv, η, hBn, hd0, hdrec, fun t => stronglyMeasurable_const,
    fun t => Filter.Eventually.of_forall fun ω => ?_, hηm, hηL, hmart, hηvar, ?_⟩
  · simp only [hζv, norm_smul, hu, mul_one, Real.norm_eq_abs]
    exact le_of_eq (abs_of_nonneg (div_nonneg _hζ (Nat.cast_nonneg N)))
  -- the exact second moment
  set a : Fin T → ℝ := fun k => responseKernel β r (T - 1 - k) with ha
  set A0 := ζ / N * ∑ k ∈ range T, responseKernel β r k with hA0
  have hpath : ∀ ω, ema β (fun t => d t ω) T = (A0 + c * gLin a ω) • u := by
    intro ω
    rw [ema_response_expansion β B (fun t => ζv t ω + η t ω) (fun t => d t ω) (hd0 ω)
      (fun t => by rw [hdrec, add_assoc]) T]
    have h1 : ∀ s ∈ range T, responseOp β B T s (ζv s ω + η s ω)
        = responseKernel β r (T - 1 - s) • ((ζ / N) • u + η s ω) := by
      intro s hs
      rw [responseOp_smul_id β r (mem_range.mp hs)]
      rfl
    rw [sum_congr rfl h1]
    simp only [smul_add, sum_add_distrib]
    have h2 : ∑ s ∈ range T, responseKernel β r (T - 1 - s) • (ζ / N) • u = A0 • u := by
      rw [← sum_smul, hA0, ← sum_range_reflect (fun k => responseKernel β r k) T, mul_sum,
        smul_smul, sum_mul]
      congr 1
      exact sum_congr rfl fun s _ => by ring
    have h3 : ∑ s ∈ range T, responseKernel β r (T - 1 - s) • η s ω = (c * gLin a ω) • u := by
      rw [← Fin.sum_univ_eq_sum_range (fun s => responseKernel β r (T - 1 - s) • η s ω) T, gLin,
        mul_sum, sum_smul]
      refine sum_congr rfl fun k _ => ?_
      rw [hηk k]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_smul, ha]
      ring_nf
    rw [h2, h3, ← add_smul]
  have hnorm : ∀ ω, ‖ema β (fun t => d t ω) T‖ ^ 2
      = A0 ^ 2 + 2 * A0 * c * gLin a ω + c ^ 2 * (gLin a ω * gLin a ω) := by
    intro ω
    rw [hpath, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hG1 : Integrable (gLin a) μ := (memLp_gLin a 1 (by simp)).integrable le_rfl
  have hG2 : Integrable (fun ω => gLin a ω * gLin a ω) μ := by
    have := (memLp_gLin a 2 (by simp)).integrable_mul (memLp_gLin a 2 (by simp))
    exact this
  have i1 : Integrable (fun ω => A0 ^ 2 + 2 * A0 * c * gLin a ω) μ :=
    (integrable_const _).add (hG1.const_mul _)
  have i2 : Integrable (fun ω => c ^ 2 * (gLin a ω * gLin a ω)) μ := hG2.const_mul _
  simp_rw [hnorm]
  rw [integral_add i1 i2, integral_add (integrable_const _) (hG1.const_mul _), integral_const,
    integral_const_mul, integral_const_mul, integral_gLin, integral_gLin_mul]
  simp only [probReal_univ, one_smul, mul_zero, add_zero]
  have hsq : ∑ k : Fin T, a k * a k = ∑ k ∈ range T, responseKernel β r k ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun s => responseKernel β r (T - 1 - s) * responseKernel β r (T - 1 - s)) T,
      ← sum_range_reflect (fun k => responseKernel β r k ^ 2) T]
    exact sum_congr rfl fun s _ => by ring
  rw [hsq, hc, Real.sq_sqrt hvN, hA0]
  ring

end

end EMA
