/-
`thm:potential_stability` (appendix D, "Perturbation memory and signed generalization").

Probability model (as in `lem:replace_one`): seed `θ ~ Q` (data-independent training randomness,
shared by both runs), dataset `S ~ P^N`, replacement copies `Z' ~ P^N`, all independent; the
coupled space is `coupled Q P = Q ⊗ (P^N ⊗ P^N)` with points `ω = (θ, (S, Z'))`, and
`S_i = update S i Z'_i`. The algorithm is any map `traj : Θ → 𝒵^N → ℕ → W` (online iterates
`w_t = traj θ S t`), `W` a real inner product space; `w_{t,i} = traj θ S_i t`,
`d_{t,i} = w_t - w_{t,i}`, `d̃_{t,i} = w̃_t - w̃_{t,i}`, `ψ_{t,i}(z) = ‖z - d_{t+1,i}‖²/2`.
`γ̃_T = E[𝓛_P(w̃_T) - 𝓛_S(w̃_T)]`, `γ_t = E[𝓛_P(w_t) - 𝓛_S(w_t)]`.

* `replace_terms_integrable` : integrability of both replace-one loss terms on the coupled space.
* `potential_stability` : `eq:potential_stability`.
* `generalization_memory` : `eq:generalization_memory`.
-/
import EMA.Generalization.PerturbationMemory
import EMA.Generalization.ReplaceOne
import EMA.Generalization.ExposureConcentration

namespace EMA

open MeasureTheory ProbabilityTheory Finset

noncomputable section

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N : ℕ}

/-- The replace-one coupling `Q ⊗ (P^N ⊗ P^N)`. -/
abbrev coupled (Q : Measure Θ) (P : Measure 𝒵) (N : ℕ) :
    Measure (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) :=
  Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P))

/-- The replaced dataset `S_i`. -/
abbrev replaced (i : Fin N) (ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) : Fin N → 𝒵 :=
  Function.update ω.2.1 i (ω.2.2 i)

lemma replace_terms_integrable {V : Type*} (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] (a : Θ → (Fin N → 𝒵) → V) (ℓ : V → 𝒵 → ℝ)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (a p.1.1 p.1.2) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (a p.1 p.2) (p.2 i))
      (Q.prod (Measure.pi fun _ : Fin N => P))) (i : Fin N) :
    Integrable (fun ω => ℓ (a ω.1 (replaced i ω)) (ω.2.1 i)) (coupled Q P N) ∧
    Integrable (fun ω => ℓ (a ω.1 ω.2.1) (ω.2.1 i)) (coupled Q P N) := by
  set μS := Measure.pi fun _ : Fin N => P
  have hassoc : MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ((ω.1, ω.2.1), ω.2.2)) (coupled Q P N) ((Q.prod μS).prod μS) :=
    (measurePreserving_prodAssoc Q μS μS).symm MeasurableEquiv.prodAssoc
  have hproj : MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) => (ω.1, ω.2.1))
      (coupled Q P N) (Q.prod μS) := measurePreserving_fst.comp hassoc
  have hπ : MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ((ω.1, ω.2.1), ω.2.2 i)) (coupled Q P N) ((Q.prod μS).prod P) :=
    ((MeasurePreserving.id (Q.prod μS)).prod (measurePreserving_eval (fun _ : Fin N => P) i)).comp
      hassoc
  have hτ : MeasurePreserving (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      (ω.1, swapCoord i ω.2)) (coupled Q P N) (coupled Q P N) :=
    (MeasurePreserving.id Q).prod (measurePreserving_swapCoord P i)
  refine ⟨?_, integrable_comp_mp hproj (hFi i)⟩
  have hH : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ℓ (a ω.1 ω.2.1) (ω.2.2 i)) (coupled Q P N) := integrable_comp_mp hπ hF
  have := integrable_comp_mp hτ hH
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp [swapCoord, replaced]

/-- Replace-one identity specialised to the coupled space (wrapper around `replace_one`). -/
lemma replace_one_coupled {V : Type*} [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] (a : Θ → (Fin N → 𝒵) → V) (ℓ : V → 𝒵 → ℝ)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (a p.1.1 p.1.2) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (a p.1 p.2) (p.2 i))
      (Q.prod (Measure.pi fun _ : Fin N => P))) :
    ∫ ω, (popRisk P ℓ (a ω.1 ω.2.1) - empRisk ℓ ω.2.1 (a ω.1 ω.2.1)) ∂(coupled Q P N)
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, (ℓ (a ω.1 (replaced i ω)) (ω.2.1 i)
          - ℓ (a ω.1 ω.2.1) (ω.2.1 i)) ∂(coupled Q P N) :=
  replace_one Q P a ℓ hF hFi

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Square integrability of `d̃_T = ∑ q_{T,t} d_t` from that of `d_t`, `t ≤ T`. -/
lemma memLp_ema_fun {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} (β : ℝ)
    {d : Ω → ℕ → W} {T : ℕ} (hd : ∀ t ≤ T, MemLp (fun ω => d ω t) 2 μ) :
    MemLp (fun ω => ema β (d ω) T) 2 μ := by
  simp_rw [ema_eq_weighted]
  exact memLp_finsetSum _ fun t ht => (hd t (Nat.lt_succ_iff.mp (mem_range.mp ht))).const_smul _

/-- `E‖X‖ ≤ (E‖X‖²)^{1/2}` on a probability space. -/
lemma integral_norm_le_sqrt {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → W} (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω‖ ∂μ ≤ √(∫ ω, ‖X ω‖ ^ 2 ∂μ) := by
  have h1 : Integrable (fun ω => ‖X ω‖) μ := (hX.integrable (by norm_num)).norm
  have h2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ := hX.integrable_norm_pow (by norm_num)
  exact Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq h1 h2)

/-- **`thm:potential_stability`, `eq:potential_stability`.**

Hypotheses: `N ≥ 1`; `0 < β < 1`; every EMA output `w̃_T = ema β (traj θ S) T` (any seed, any
dataset) lies in a set `K` on which every `ℓ(·; z)` is `A`-Lipschitz, `A ≥ 0` (the paper's
"relevant convex parameter region"; convexity is not needed); integrable risks (the two
integrability conditions of `lem:replace_one` for the EMA output); the coupled differences
`d_{t,i}`, `t ≤ T`, are square integrable. Conclusion:
`|γ̃_T| ≤ (A/N) ∑_i (∑_t q_{T,t} E‖d_{t,i}‖² - 2(1-β) ∑_{t<T} β^{T-t} E ψ_{t,i}(d̃_{t,i}))^{1/2}`. -/
theorem potential_stability [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] {β : ℝ} (_hβ0 : 0 < β) (_hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ) (K : Set W)
    (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hd : ∀ i : Fin N, ∀ t ≤ T, MemLp (fun ω => traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t) 2
      (coupled Q P N)) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ A / N * ∑ i, √(∑ t ∈ range (T + 1), weight β T t
          * ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2 ∂(coupled Q P N)
        - 2 * (1 - β) * ∑ t ∈ range T, β ^ (T - t)
          * ∫ ω, psiPot (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) t
              (ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) t)
            ∂(coupled Q P N)) := by
  set ν := coupled Q P N with hν
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [replace_one_coupled Q P (fun θ S => ema β (traj θ S) T) ℓ hF hFi, abs_mul,
    abs_of_pos (inv_pos.mpr hN), div_eq_inv_mul, mul_assoc, mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  -- notation for the paired difference
  set d : (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) → ℕ → W :=
    fun ω s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s with hddef
  have hdi : ∀ t ≤ T, MemLp (fun ω => d ω t) 2 ν := hd i
  have hdt : ∀ ω, ema β (traj ω.1 ω.2.1) T - ema β (traj ω.1 (replaced i ω)) T = ema β (d ω) T :=
    fun ω => (ema_sub β _ _ T).symm
  have hE := memLp_ema_fun β hdi (μ := ν)
  -- Lipschitz step
  have hpt : ∀ ω, |ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
      - ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)| ≤ A * ‖ema β (d ω) T‖ := by
    intro ω
    rw [abs_sub_comm, ← hdt]
    exact hLip _ _ (hK _ _) _ (hK _ _)
  have h1 : |∫ ω, (ℓ (ema β (traj ω.1 (replaced i ω)) T) (ω.2.1 i)
      - ℓ (ema β (traj ω.1 ω.2.1) T) (ω.2.1 i)) ∂ν| ≤ A * ∫ ω, ‖ema β (d ω) T‖ ∂ν := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
      ((hE.integrable (by norm_num)).norm.const_mul A) (Filter.Eventually.of_forall hpt)
  -- energy identity in expectation
  have hψi : ∀ t < T, Integrable (fun ω => psiPot (d ω) t (ema β (d ω) t)) ν := by
    intro t ht
    have h := (memLp_ema_fun β (fun s hs => hdi s (by omega)) (μ := ν) (T := t)).sub
      (hdi (t + 1) (by omega))
    exact (h.integrable_norm_pow (by norm_num)).const_mul _
  have hdsq : ∀ t ≤ T, Integrable (fun ω => ‖d ω t‖ ^ 2) ν := fun t ht =>
    (hdi t ht).integrable_norm_pow (by norm_num)
  have henergy : ∫ ω, ‖ema β (d ω) T‖ ^ 2 ∂ν
      = ∑ t ∈ range (T + 1), weight β T t * ∫ ω, ‖d ω t‖ ^ 2 ∂ν
        - 2 * (1 - β) * ∑ t ∈ range T, β ^ (T - t) * ∫ ω, psiPot (d ω) t (ema β (d ω) t) ∂ν := by
    have hpath : (fun ω => ‖ema β (d ω) T‖ ^ 2) = fun ω =>
        ∑ t ∈ range (T + 1), weight β T t * ‖d ω t‖ ^ 2
          - 2 * (1 - β) * ∑ t ∈ range T, β ^ (T - t) * psiPot (d ω) t (ema β (d ω) t) :=
      funext fun ω => (perturbation_energy β (d ω) T).2.2
    have hA1 : ∀ t ∈ range (T + 1), Integrable (fun ω => weight β T t * ‖d ω t‖ ^ 2) ν :=
      fun t ht => (hdsq t (Nat.lt_succ_iff.mp (mem_range.mp ht))).const_mul _
    have hA2 : ∀ t ∈ range T, Integrable (fun ω => β ^ (T - t)
        * psiPot (d ω) t (ema β (d ω) t)) ν :=
      fun t ht => (hψi t (mem_range.mp ht)).const_mul _
    have hB : Integrable (fun ω => 2 * (1 - β) * ∑ t ∈ range T, β ^ (T - t)
        * psiPot (d ω) t (ema β (d ω) t)) ν := (integrable_finsetSum _ hA2).const_mul _
    rw [hpath, integral_sub (integrable_finsetSum _ hA1) hB, integral_finsetSum _ hA1,
      integral_const_mul, integral_finsetSum _ hA2]
    simp_rw [integral_const_mul]
  calc _ ≤ A * ∫ ω, ‖ema β (d ω) T‖ ∂ν := h1
    _ ≤ A * √(∫ ω, ‖ema β (d ω) T‖ ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_sqrt hE) hA
    _ = _ := by rw [henergy]

/-- The convex hull of two histories up to time `T`. -/
def pairHull (w v : ℕ → W) (T : ℕ) : Set W :=
  convexHull ℝ ((w '' Set.Iic T) ∪ (v '' Set.Iic T))

/-- **`thm:potential_stability`, `eq:generalization_memory`.**

Hypotheses: `N ≥ 1`; `0 < β < 1`; for every coupled outcome, every replaced index `i` and every
`z`, `ℓ(·; z)` has derivative `Jl z x` within the convex hull of the two coupled histories
`{w_t, w_{t,i} : t ≤ T}`, and this derivative is `L`-Lipschitz there (`L ≥ 0`); the losses at
the EMA output and at every `w_t`, `t ≤ T`, satisfy the integrability conditions of
`lem:replace_one`; and the right-hand integrands are integrable. Conclusion:
`|γ̃_T - ∑_t q_{T,t} γ_t| ≤ L/(√2 N) ∑_i E[(√c_T + √c_{T,i}) (∑_t q_{T,t} ‖d_{t,i}‖²)^{1/2}]`. -/
theorem generalization_memory [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (Jl : 𝒵 → W → W →L[ℝ] ℝ) (T : ℕ)
    {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)), ∀ i z,
      ∀ x ∈ pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T,
        HasFDerivWithinAt (fun w => ℓ w z) (Jl z x)
          (pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T) x)
    (hLip : ∀ ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)), ∀ i z,
      ∀ x ∈ pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T,
      ∀ y ∈ pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T,
        ‖Jl z x - Jl z y‖ ≤ L * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hFt : ∀ t ≤ T, Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (traj p.1.1 p.1.2 t) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFti : ∀ t ≤ T, ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (traj p.1 p.2 t) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hR : ∀ i : Fin N, Integrable (fun ω =>
      (√(histMin β (traj ω.1 ω.2.1) T) + √(histMin β (traj ω.1 (replaced i ω)) T))
        * √(∑ t ∈ range (T + 1), weight β T t
            * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2)) (coupled Q P N)) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (traj ω.1 ω.2.1 t)
        - empRisk ℓ ω.2.1 (traj ω.1 ω.2.1 t)) ∂(coupled Q P N)|
      ≤ L / (√2 * N) * ∑ i, ∫ ω,
          (√(histMin β (traj ω.1 ω.2.1) T) + √(histMin β (traj ω.1 (replaced i ω)) T))
            * √(∑ t ∈ range (T + 1), weight β T t
                * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2) ∂(coupled Q P N) := by
  set ν := coupled Q P N with hν
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hmem : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  -- replace-one for the EMA output and each iterate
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
  -- integrability of all terms
  have hIe := fun i => replace_terms_integrable Q P (fun θ S => ema β (traj θ S) T) ℓ hF hFi i
  have hIt := fun t (ht : t ≤ T) i =>
    replace_terms_integrable Q P (fun θ S => traj θ S t) ℓ (hFt t ht) (hFti t ht) i
  -- the combined integrand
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
  rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hN),
    show L / (√2 * N) = (N : ℝ)⁻¹ * (L / √2) by field_simp, mul_assoc, mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  -- pathwise bound
  have hpt : ∀ ω, |G i ω| ≤ L / √2 * ((√(histMin β (traj ω.1 ω.2.1) T)
      + √(histMin β (traj ω.1 (replaced i ω)) T))
        * √(∑ t ∈ range (T + 1), weight β T t
            * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2)) := by
    intro ω
    set w := traj ω.1 ω.2.1
    set v := traj ω.1 (replaced i ω)
    have hconv : Convex ℝ (pairHull w v T) := convex_convexHull ℝ _
    have hw : ∀ t ≤ T, w t ∈ pairHull w v T := fun t ht =>
      subset_convexHull ℝ _ (Or.inl ⟨t, Set.mem_Iic.mpr ht, rfl⟩)
    have hv : ∀ t ≤ T, v t ∈ pairHull w v T := fun t ht =>
      subset_convexHull ℝ _ (Or.inr ⟨t, Set.mem_Iic.mpr ht, rfl⟩)
    have h := representation_defect_le hβ0.le hβ1.le w v T hL hconv hw hv
      (hgrad ω i (ω.2.1 i)) (hLip ω i (ω.2.1 i))
    have hGe : G i ω = -((ℓ (ema β w T) (ω.2.1 i)
        - ∑ t ∈ range (T + 1), weight β T t * ℓ (w t) (ω.2.1 i))
        - (ℓ (ema β v T) (ω.2.1 i) - ∑ t ∈ range (T + 1), weight β T t * ℓ (v t) (ω.2.1 i))) := by
      simp only [hG, w, v, mul_sub, sum_sub_distrib]; ring
    rw [hGe, abs_neg]
    calc _ ≤ _ := h
      _ = _ := by ring
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
    ((hR i).const_mul _) (Filter.Eventually.of_forall hpt)

end

end EMA
