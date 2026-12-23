/-
`thm:sample_propagation` (appendix D, "Propagation and cancellation of sample influence") for
general deterministic schedules `β : ℕ → ℝ`.

Setting of the replace-one statements: as in `EMA.Generalization.PotentialStability` (seed
`θ ~ Q` shared by both runs, `S ~ P^N`, copies `Z' ~ P^N`, all independent; `S_i` replaces `Z_i`).

* `responseKernel_eq_Ioc` : `∑_{t=s+1}^T q_{T,t} r^{t-1-s} = H_{T,s}(r)`.
* `abs_gap_le_sum` : `|γ̃_T| ≤ (A/N) ∑_i E‖d̃_{T,i}‖`.
* `sample_propagation` : `eq:sample_propagation` (first-moment clause).
* `sample_rate` : the constant-coefficient chain of `eq:sample_rate`.
-/
import EMA.Generalization.PotentialStability
import EMA.Generalization.RetainedResponse
import EMA.Generalization.ResponseMass

namespace EMA

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

/-- `∑_{t=s+1}^T q_{T,t} r^{t-1-s} = H_{T,s}(r)`. -/
lemma responseKernel_eq_Ioc (β : ℕ → ℝ) (r : ℝ) (s T : ℕ) :
    ∑ t ∈ Ioc s T, weight β T t * r ^ (t - 1 - s) = responseKernel β r T s := by
  unfold responseKernel
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_Ioc, mem_Icc]
  omega

/-! ### First-moment propagation -/

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N : ℕ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `|γ̃_T| ≤ (A/N) ∑_i E‖d̃_{T,i}‖` from replace-one and the Lipschitz property. -/
lemma abs_gap_le_sum [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵)
    [IsProbabilityMeasure P] (β : ℕ → ℝ) (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ)
    (K : Set W) (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ}
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hdI : ∀ i : Fin N, Integrable (fun ω => A * ‖ema β (fun s => traj ω.1 ω.2.1 s
      - traj ω.1 (replaced i ω) s) T‖) (coupled Q P N)) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ (N : ℝ)⁻¹ * ∑ i, ∫ ω, A * ‖ema β (fun s => traj ω.1 ω.2.1 s
          - traj ω.1 (replaced i ω) s) T‖ ∂(coupled Q P N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [replace_one_coupled Q P (fun θ S => ema β (traj θ S) T) ℓ hF hFi, abs_mul,
    abs_of_pos (inv_pos.mpr hN)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) (hdI i)
    (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [abs_sub_comm, ema_sub]
  exact hLip _ _ (hK _ _) _ (hK _ _)

/-- The constant-coefficient chain of `eq:sample_rate` (`r_t = r < 1`, `ζ_t = ζ ≥ 0`) for any
schedule `β : ℕ → ℝ` with `0 ≤ β_t ≤ 1`:
`(A/N) ∑_s ζ ∑_{t=s+1}^T q_{T,t} r^{t-1-s} = Aζ/N ∑_{s<T} H_{T,s}(r) = Aζ(1-ρ_T(r))/(N(1-r))
≤ Aζ(1-r^T)/(N(1-r))`. -/
theorem sample_rate {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {A ζ : ℝ} (hA : 0 ≤ A) (hζ : 0 ≤ ζ) (N T : ℕ) :
    A / N * ∑ s ∈ range T, ζ * ∑ t ∈ Ioc s T, weight β T t * ∏ _j ∈ Ioo s t, r
        = A * ζ / N * ∑ s ∈ range T, responseKernel β r T s ∧
    A * ζ / N * ∑ s ∈ range T, responseKernel β r T s
        = A * ζ * (1 - rhoT β r T) / (N * (1 - r)) ∧
    A * ζ * (1 - rhoT β r T) / (N * (1 - r)) ≤ A * ζ * (1 - r ^ T) / (N * (1 - r)) := by
  have h1r : 0 < 1 - r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ∑ s ∈ range T, ζ * ∑ t ∈ Ioc s T, weight β T t * ∏ _j ∈ Ioo s t, r
        = ζ * ∑ s ∈ range T, responseKernel β r T s := by
      rw [← mul_sum]
      refine congrArg (ζ * ·) (sum_congr rfl fun s _ => ?_)
      rw [← responseKernel_eq_Ioc β r s T]
      refine sum_congr rfl fun t _ => ?_
      rw [prod_const, Nat.card_Ioo, show t - s - 1 = t - 1 - s by omega]
    rw [hsum]; ring
  · rw [response_first_mass β hr1.ne]; field_simp
  · have hρ : r ^ T ≤ rhoT β r T := by
      unfold rhoT
      calc r ^ T = ∑ t ∈ range (T + 1), weight β T t * r ^ T := by
            rw [← sum_mul, weight_sum, one_mul]
        _ ≤ _ := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_succ_iff.mp (mem_range.mp ht)))
            (weight_nonneg hβ0 hβ1 T t)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases hN.eq_or_lt with h | h
    · rw [← h]; simp
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hζ)

/-- **`thm:sample_propagation`, `eq:sample_propagation`.**

Hypotheses: `N ≥ 1`, `0 < β_t < 1`; `ℓ(·; z)` is `A`-Lipschitz (`A ≥ 0`) on a set `K` containing
every EMA output; integrable risks (conditions of `lem:replace_one`); integrable paired
differences `d_{t,i}`, `t ≤ T`; `Δ` dominates `N⁻¹ ∑_i E‖d_{t,i}‖` for `t ≤ T`, `Δ_t ≥ 0`,
`Δ_0 = 0`, `Δ_{t+1} ≤ r_t Δ_t + ζ_t/N` with deterministic `r_t, ζ_t ≥ 0`. Conclusion:
`|γ̃_T| ≤ (A/N) ∑_{s<T} ζ_s ∑_{t=s+1}^T q_{T,t} ∏_{j=s+1}^{t-1} r_j`. -/
theorem sample_propagation [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵)
    [IsProbabilityMeasure P] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ) (K : Set W)
    (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hd : ∀ i : Fin N, ∀ t ≤ T, Integrable (fun ω => traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t)
      (coupled Q P N))
    (Δ r ζ : ℕ → ℝ)
    (hΔ : ∀ t ≤ T, (N : ℝ)⁻¹ * ∑ i, ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖
      ∂(coupled Q P N) ≤ Δ t)
    (hΔ0 : Δ 0 = 0) (hΔnn : ∀ t, 0 ≤ Δ t) (hr : ∀ t, 0 ≤ r t) (hζ : ∀ t, 0 ≤ ζ t)
    (hrec : ∀ t, Δ (t + 1) ≤ r t * Δ t + ζ t / N) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ A / N * ∑ s ∈ range T, ζ s * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j := by
  set ν := coupled Q P N
  have hmem : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hq0 : ∀ t, 0 ≤ weight β T t :=
    weight_nonneg (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) T
  have hdeI : ∀ i : Fin N, Integrable (fun ω => ema β (fun s => traj ω.1 ω.2.1 s
      - traj ω.1 (replaced i ω) s) T) ν := by
    intro i
    simp_rw [ema_eq_weighted]
    exact integrable_finsetSum _ fun t ht => (hd i t (hmem t ht)).smul _
  have hgap := abs_gap_le_sum Q P β traj ℓ T K hK hLip hF hFi fun i => (hdeI i).norm.const_mul A
  refine hgap.trans ?_
  have hstep : ∀ i : Fin N, ∫ ω, A * ‖ema β (fun s => traj ω.1 ω.2.1 s
      - traj ω.1 (replaced i ω) s) T‖ ∂ν
      ≤ A * ∑ t ∈ range (T + 1), weight β T t
          * ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ∂ν := by
    intro i
    have hti : ∀ t ∈ range (T + 1), Integrable (fun ω => weight β T t
        * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖) ν :=
      fun t ht => (hd i t (hmem t ht)).norm.const_mul _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc ∫ ω, ‖ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) T‖ ∂ν
        ≤ ∫ ω, ∑ t ∈ range (T + 1), weight β T t
            * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ∂ν := by
          refine integral_mono (hdeI i).norm (integrable_finsetSum _ hti) fun ω => ?_
          rw [ema_eq_weighted]
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq0 t)]
      _ = _ := by
          rw [integral_finsetSum _ hti]
          exact sum_congr rfl fun t _ => integral_const_mul _ _
  have hΔsum : (N : ℝ)⁻¹ * ∑ i, A * ∑ t ∈ range (T + 1), weight β T t
        * ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ∂ν
      ≤ A * ∑ t ∈ range (T + 1), weight β T t * Δ t := by
    rw [← mul_sum, ← mul_assoc, mul_comm (N : ℝ)⁻¹ A, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [← mul_sum, ← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΔ t (hmem t ht)) (hq0 t)
  have hret := retained_scalar_response hβ0 hβ1 Δ (fun t => ζ t / N) r hΔnn
    (fun t => div_nonneg (hζ t) (Nat.cast_nonneg N)) hr hΔ0 hrec T
  calc (N : ℝ)⁻¹ * ∑ i, ∫ ω, A * ‖ema β (fun s => traj ω.1 ω.2.1 s
          - traj ω.1 (replaced i ω) s) T‖ ∂ν
      ≤ (N : ℝ)⁻¹ * ∑ i, A * ∑ t ∈ range (T + 1), weight β T t
          * ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ∂ν :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hstep i) (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ ≤ A * ∑ t ∈ range (T + 1), weight β T t * Δ t := hΔsum
    _ ≤ A * ∑ s ∈ range T, ζ s / N * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j :=
        mul_le_mul_of_nonneg_left hret hA
    _ = A / N * ∑ s ∈ range T, ζ s * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j := by
        rw [Finset.mul_sum (range T) _ A, Finset.mul_sum (range T) _ (A / N)]
        exact sum_congr rfl fun s _ => by ring

end

end EMA
