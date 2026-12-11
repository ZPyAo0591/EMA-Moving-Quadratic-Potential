/-
`thm:correlated_predictive_benefit` (appendix D).

Training randomness: a probability space `(Ω, m₀, μ)`. Parameters: a real Hilbert space `E`
(paper `ℝ^d`) with its Borel σ-algebra, second countable (so that the support of a law is
conull). The history is `w_t(ω) = w̄_t + a_t(ω)` with deterministic `w̄`. The two-sided
comparison conditions of `thm:predictive_benefit` hold for `ν = P` and almost every realised history,
with deterministic constants and `μ s̲² ≥ m_P`.

* `correlated_predictive_benefit` : `eq:correlated_predictive_benefit`.
* `stationary_predictive_benefit` : `eq:finite_stationary_benefit` (AR(1) innovations).
-/
import EMA.Generalization.CorrelatedHistory
import EMA.Geometry.KernelFactors

namespace EMA

open Finset MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {Ω E X Y F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The translated supports `⋃_{t ≤ T} (w̄_t + supp ρ)` of a law `ρ` on `E`. -/
def translatedSupports (wbar : ℕ → E) (T : ℕ) (ρ : Measure E) : Set E :=
  ⋃ t ∈ Set.Iic T, (fun x => wbar t + x) '' ρ.support

omit [CompleteSpace E] [SecondCountableTopology E] in
lemma mem_translatedSupports {wbar : ℕ → E} {T t : ℕ} (ht : t ≤ T) {ρ : Measure E} {x : E}
    (hx : x ∈ ρ.support) : wbar t + x ∈ translatedSupports wbar T ρ :=
  Set.mem_biUnion (Set.mem_Iic.mpr ht) ⟨x, hx, rfl⟩

omit [CompleteSpace E] in
/-- A function Lipschitz on the support of a law is a.e.-strongly measurable for that law. -/
lemma aestronglyMeasurable_of_lipschitz_support {ρ : Measure E} {φ : E → ℝ} {A : ℝ}
    (hφ : ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, |φ x - φ y| ≤ A * ‖x - y‖) :
    AEStronglyMeasurable φ ρ := by
  have hc : ContinuousOn φ ρ.support := by
    refine (LipschitzOnWith.of_dist_le' (K := A) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm]; exact hφ x hx y hy
  have h := hc.aestronglyMeasurable (μ := ρ) Measure.isClosed_support.measurableSet
  have hae : ∀ᵐ x ∂ρ, x ∈ ρ.support := Measure.support_mem_ae
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h

/-- **`thm:correlated_predictive_benefit`, `eq:correlated_predictive_benefit`.**

Hypotheses: `0 < β < 1`; for every `ω` the comparison conditions hold for the history
`t ↦ w̄_t + a_t(ω)`, `ν = P`, with deterministic `ℓp, f, J, M ≥ 0, a_L, μ, H, s̲, s̄`, and
`m_P = ∫ a_L M dP ≤ μ s̲²`; the `a_t` are a.e.-measurable with a common marginal law
(`μ.map (a t) = μ.map (a 0)`), centred and square integrable, with `E⟨a_i, a_j⟩ = V r^{|i-j|}`,
`V ≥ 0`, `0 ≤ r < 1`; `‖w̄_{t+1} - w̄_t‖ ≤ υ`; `𝓛_P` is `A`-Lipschitz (`A ≥ 0`) on the
translated supports `⋃_{t ≤ T}(w̄_t + supp law(a_0))`; and the risks `𝓛_P(w_t)`, `t ≤ T`, and
`𝓛_P(w_T) - 𝓛_P(w̃_T)` are integrable. Conclusion: both inequalities of
`eq:correlated_predictive_benefit`, with `χ*_T(β, r) = chiStar β r T`. -/
theorem correlated_predictive_benefit [IsProbabilityMeasure μ] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {T : ℕ} (P : Measure (X × Y)) (ℓp : F → Y → ℝ) (gl : Y → F → F →L[ℝ] ℝ)
    (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ) (hM : ∀ x, 0 ≤ M x)
    (aL : X → Y → ℝ) {μc H sl su : ℝ} (wbar : ℕ → E) (a : ℕ → Ω → E)
    (hC : ∀ᵐ ω ∂μ, ComparisonConditions β P ℓp gl f J M aL μc H sl su
      (fun t => wbar t + a t ω) T)
    (hdom : ∫ p, aL p.1 p.2 * M p.1 ∂P ≤ μc * sl ^ 2)
    (hmeas : ∀ t, AEMeasurable (a t) μ) (hlaw : ∀ t, μ.map (a t) = μ.map (a 0))
    (hL2 : ∀ t ≤ T, MemLp (a t) 2 μ) (hcent : ∀ t ≤ T, ∫ ω, a t ω ∂μ = 0)
    {V r : ℝ} (_hV : 0 ≤ V) (_hr0 : 0 ≤ r) (_hr1 : r < 1)
    (hcov : ∀ i ≤ T, ∀ j ≤ T, ∫ ω, ⟪a i ω, a j ω⟫ ∂μ = V * r ^ (Int.natAbs ((i : ℤ) - j)))
    {υ : ℝ} (hυ : ∀ t, ‖wbar (t + 1) - wbar t‖ ≤ υ)
    {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ x ∈ translatedSupports wbar T (μ.map (a 0)),
      ∀ y ∈ translatedSupports wbar T (μ.map (a 0)),
        |predRisk P ℓp f x - predRisk P ℓp f y| ≤ A * ‖x - y‖)
    (hLint : ∀ t ≤ T, Integrable (fun ω => predRisk P ℓp f (wbar t + a t ω)) μ)
    (hXint : Integrable (fun ω => predRisk P ℓp f (wbar T + a T ω)
      - predRisk P ℓp f (ema β (fun t => wbar t + a t ω) T)) μ) :
    (μc * sl ^ 2 - ∫ p, aL p.1 p.2 * M p.1 ∂P) * V / 2 * (1 - chiStar β r T)
        - A * υ * β * (1 - β ^ T) / (1 - β)
      ≤ ∫ ω, (predRisk P ℓp f (wbar T + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar t + a t ω) T)) ∂μ ∧
    ∫ ω, (predRisk P ℓp f (wbar T + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar t + a t ω) T)) ∂μ
      ≤ (H * su ^ 2 + ∫ p, aL p.1 p.2 * M p.1 ∂P) / 2
          * (V * (1 - chiStar β r T)
            + υ ^ 2 * β * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
              / (1 - β) ^ 2)
        + A * υ * β * (1 - β ^ T) / (1 - β) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  set L := predRisk P ℓp f with hLdef
  set m := ∫ p, aL p.1 p.2 * M p.1 ∂P with hm
  obtain ⟨ω₀, hω₀⟩ := hC.exists
  have hm0 : 0 ≤ m := integral_nonneg fun p => mul_nonneg (hω₀.ha _ _) (hM _)
  have hH0 : 0 ≤ H := hω₀.hH
  have hυ0 : 0 ≤ υ := (norm_nonneg _).trans (hυ 0)
  have h1β : 0 < 1 - β := by linarith
  have hmemT : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  -- expected potential
  obtain ⟨hci, hcE⟩ := expected_two_histMin_correlated β wbar hL2 hcent hcov (μ := μ)
  -- deterministic mean potential
  have hcbar0 : 0 ≤ histMin β wbar T := histMin_nonneg hβ0.le hβ1.le wbar T
  have hcbar : 2 * histMin β wbar T
      ≤ υ ^ 2 * β * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) / (1 - β) ^ 2 := by
    have h := (geometry_constant_exact_bound hβ0 hβ1 (wbar 0) (zero_le_one' ℝ)
      (fun t => wbar t - wbar (t + 1)) (fun t => by rw [norm_sub_rev]; exact hυ t) T).1
    rw [online_telescope] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  -- the support of the common law
  set ρ := μ.map (a 0) with hρ
  have hsupp_ae : ∀ s, ∀ᵐ ω ∂μ, a s ω ∈ ρ.support := by
    intro s
    have h0 : ∀ᵐ x ∂(μ.map (a s)), x ∈ ρ.support := by
      rw [hlaw s]; exact Measure.support_mem_ae
    exact (ae_map_iff (hmeas s) Measure.isClosed_support.measurableSet).mp h0
  have hφmeas : ∀ t ≤ T, AEStronglyMeasurable (fun x => L (wbar t + x)) ρ := by
    intro t ht
    refine aestronglyMeasurable_of_lipschitz_support (A := A) fun x hx y hy => ?_
    have := hLip _ (mem_translatedSupports ht hx) _ (mem_translatedSupports ht hy)
    simpa [hLdef] using this
  -- transfer `E L(w̄_t + a_t) = E L(w̄_t + a_T)`
  have htransfer : ∀ t ≤ T, ∫ ω, L (wbar t + a t ω) ∂μ = ∫ ω, L (wbar t + a T ω) ∂μ ∧
      Integrable (fun ω => L (wbar t + a T ω)) μ := by
    intro t ht
    have hab : μ.map (a t) = μ.map (a T) := by rw [hlaw t, hlaw T]
    have hφ : AEStronglyMeasurable (fun x => L (wbar t + x)) (μ.map (a t)) := by
      rw [hlaw t]; exact hφmeas t ht
    obtain ⟨h1, h2⟩ := integral_comp_eq_of_map_eq (hmeas t) (hmeas T) hab hφ
    exact ⟨h1, h2.mp (hLint t ht)⟩
  -- objective lag
  have hp : ∀ ω, objLag β L (fun t => wbar t + a t ω) T
      = ∑ t ∈ range (T + 1), weight β T t * L (wbar t + a t ω) - L (wbar T + a T ω) := by
    intro ω; rw [objLag_eq]
  have hsumI : Integrable (fun ω => ∑ t ∈ range (T + 1), weight β T t * L (wbar t + a t ω)) μ :=
    integrable_finsetSum _ fun t ht => (hLint t (hmemT t ht)).const_mul _
  have hpI : Integrable (fun ω => objLag β L (fun t => wbar t + a t ω) T) μ := by
    simp_rw [hp]; exact hsumI.sub (hLint T le_rfl)
  have hpE : |∫ ω, objLag β L (fun t => wbar t + a t ω) T ∂μ|
      ≤ A * υ * β * (1 - β ^ T) / (1 - β) := by
    simp_rw [hp]
    rw [integral_sub hsumI (hLint T le_rfl), integral_finsetSum _ fun t ht =>
      (hLint t (hmemT t ht)).const_mul _]
    have e : ∑ t ∈ range (T + 1), ∫ ω, weight β T t * L (wbar t + a t ω) ∂μ
        - ∫ ω, L (wbar T + a T ω) ∂μ
        = ∑ t ∈ range (T + 1), weight β T t
            * (∫ ω, L (wbar t + a T ω) ∂μ - ∫ ω, L (wbar T + a T ω) ∂μ) := by
      have h1 : ∑ t ∈ range (T + 1), weight β T t
            * (∫ ω, L (wbar t + a T ω) ∂μ - ∫ ω, L (wbar T + a T ω) ∂μ)
          = ∑ t ∈ range (T + 1), weight β T t * ∫ ω, L (wbar t + a T ω) ∂μ
            - ∫ ω, L (wbar T + a T ω) ∂μ := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, weight_sum, one_mul]
      rw [h1]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      rw [integral_const_mul, (htransfer t (hmemT t ht)).1]
    rw [e]
    have hterm : ∀ t ∈ range (T + 1),
        |∫ ω, L (wbar t + a T ω) ∂μ - ∫ ω, L (wbar T + a T ω) ∂μ| ≤ A * (υ * ((T : ℝ) - t)) := by
      intro t ht
      have htT := hmemT t ht
      rw [← integral_sub (htransfer t htT).2 (hLint T le_rfl)]
      refine (abs_integral_le_integral_abs).trans ?_
      have hb : ∀ᵐ ω ∂μ, |L (wbar t + a T ω) - L (wbar T + a T ω)| ≤ A * (υ * ((T : ℝ) - t)) := by
        filter_upwards [hsupp_ae T] with ω hω
        have := hLip _ (mem_translatedSupports htT hω) _ (mem_translatedSupports le_rfl hω)
        calc _ ≤ A * ‖wbar t + a T ω - (wbar T + a T ω)‖ := by simpa [hLdef] using this
          _ = A * ‖wbar t - wbar T‖ := by congr 2; abel
          _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sub_le_of_steps wbar hυ htT) hA
      calc ∫ ω, |L (wbar t + a T ω) - L (wbar T + a T ω)| ∂μ
          ≤ ∫ _ω, A * (υ * ((T : ℝ) - t)) ∂μ :=
            integral_mono_ae ((htransfer t htT).2.sub (hLint T le_rfl)).abs
              (integrable_const _) hb
        _ = _ := by simp
    calc |∑ t ∈ range (T + 1), weight β T t
            * (∫ ω, L (wbar t + a T ω) ∂μ - ∫ ω, L (wbar T + a T ω) ∂μ)|
        ≤ ∑ t ∈ range (T + 1), |weight β T t
            * (∫ ω, L (wbar t + a T ω) ∂μ - ∫ ω, L (wbar T + a T ω) ∂μ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ range (T + 1), weight β T t * (A * (υ * ((T : ℝ) - t))) := by
          refine sum_le_sum fun t ht => ?_
          rw [abs_mul, abs_of_nonneg (weight_nonneg hβ0.le hβ1.le T t)]
          exact mul_le_mul_of_nonneg_left (hterm t ht) (weight_nonneg hβ0.le hβ1.le T t)
      _ = A * υ * ∑ t ∈ range (T + 1), weight β T t * ((T : ℝ) - t) := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      _ = A * υ * β * (1 - β ^ T) / (1 - β) := by
          rw [memory_age hβ1.ne]; ring
  -- pathwise sandwich, integrated
  have hsand := expected_benefit_of_sandwich hXint hci hpI (by positivity : 0 ≤ H * su ^ 2 + m)
    (a := μc * sl ^ 2 - m) (lo := histMin β wbar T + V * (1 - chiStar β r T) / 2)
    (hi := histMin β wbar T + V * (1 - chiStar β r T) / 2)
    (pl := -(A * υ * β * (1 - β ^ T) / (1 - β))) (pu := A * υ * β * (1 - β ^ T) / (1 - β))
    (hC.mono fun _ h => (predictive_benefit hβ0.le hβ1.le h).1)
    (hC.mono fun _ h => (predictive_benefit hβ0.le hβ1.le h).2)
    (by linarith) (by linarith) (by linarith [(abs_le.mp hpE).1]) (by linarith [(abs_le.mp hpE).2])
  have hmax1 : max (μc * sl ^ 2 - m) 0 = μc * sl ^ 2 - m := max_eq_left (by linarith)
  have hmax2 : max (-(μc * sl ^ 2 - m)) 0 = 0 := max_eq_right (by linarith)
  rw [hmax1, hmax2] at hsand
  obtain ⟨hlo, hup⟩ := hsand
  have hcoef : 0 ≤ μc * sl ^ 2 - m := by linarith
  constructor
  · nlinarith [mul_nonneg hcoef hcbar0]
  · have hb : 0 ≤ H * su ^ 2 + m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcbar hb]

/-! ### Stationary specialization -/

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The constant history has zero historical potential. -/
lemma histMin_const (β : ℝ) (c : E) (T : ℕ) : histMin β (fun _ => c) T = 0 := by
  have h := two_histMin_endpoint β (fun _ : ℕ => c) T
  rw [ema_eq_weighted, ← sum_mul, ← sum_smul, weight_sum, one_mul, one_smul, sub_self] at h
  linarith

omit [SecondCountableTopology E] in
/-- **`thm:correlated_predictive_benefit`, `eq:finite_stationary_benefit`.**

Model: `w_t = w̄ + a_t` with constant mean, `a_{t+1} = r a_t - α η_t`, `r = 1 - αλ ∈ [0,1)`,
`α > 0`; `(ℱ_t)` a filtration with `a_0` `ℱ_0`-measurable; `η_t` square integrable,
`ℱ_{t+1}`-measurable martingale differences (`E[η_t | ℱ_t] = 0`) with `E‖η_t‖² = σ²/b₀`,
`b₀ > 0`; stationary initialization: square-integrable `a_0`, and the centred marginals of all
`a_t` have a common law. The comparison conditions hold for almost every realised history with
deterministic constants, the map `x ↦ 𝓛_P(w̄ + x)` is a.e.-measurable for the common law, and the
risks are integrable. Conclusion: both inequalities of `eq:finite_stationary_benefit`. The
condition `μ s̲² ≥ m_P` is not needed here (the expected potential is computed exactly). -/
theorem stationary_predictive_benefit [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (P : Measure (X × Y)) (ℓp : F → Y → ℝ)
    (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ)
    (hM : ∀ x, 0 ≤ M x) (aL : X → Y → ℝ) {μc H sl su : ℝ} (wbar : E) (a η : ℕ → Ω → E)
    (hC : ∀ᵐ ω ∂μ, ComparisonConditions β P ℓp gl f J M aL μc H sl su
      (fun t => wbar + a t ω) T)
    {α lam σ b₀ : ℝ} (hα : 0 < α) (hb₀ : 0 < b₀) (hr0 : 0 ≤ 1 - α * lam) (hr1 : 1 - α * lam < 1)
    (hrec : ∀ t ω, a (t + 1) ω = (1 - α * lam) • a t ω - α • η t ω)
    (ha0m : StronglyMeasurable[ℱ 0] (a 0)) (ha0L : MemLp (a 0) 2 μ)
    (hηm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t)) (hηL : ∀ t, MemLp (η t) 2 μ)
    (hmart : ∀ t, μ[η t | ℱ t] =ᵐ[μ] 0) (hηvar : ∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂μ = σ ^ 2 / b₀)
    (hlaw : ∀ t, μ.map (a t) = μ.map (a 0)) (hcent : ∀ t, ∫ ω, a t ω ∂μ = 0)
    (hLm : AEStronglyMeasurable (fun x => predRisk P ℓp f (wbar + x)) (μ.map (a 0)))
    (hLint : ∀ t ≤ T, Integrable (fun ω => predRisk P ℓp f (wbar + a t ω)) μ)
    (hXint : Integrable (fun ω => predRisk P ℓp f (wbar + a T ω)
      - predRisk P ℓp f (ema β (fun t => wbar + a t ω) T)) μ) :
    α * σ ^ 2 * (μc * sl ^ 2 - ∫ p, aL p.1 p.2 * M p.1 ∂P) / (2 * b₀ * lam * (2 - α * lam))
        * (1 - chiStar β (1 - α * lam) T)
      ≤ ∫ ω, (predRisk P ℓp f (wbar + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar + a t ω) T)) ∂μ ∧
    ∫ ω, (predRisk P ℓp f (wbar + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar + a t ω) T)) ∂μ
      ≤ α * σ ^ 2 * (H * su ^ 2 + ∫ p, aL p.1 p.2 * M p.1 ∂P) / (2 * b₀ * lam * (2 - α * lam))
        * (1 - chiStar β (1 - α * lam) T) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  set r := 1 - α * lam with hr
  set L := predRisk P ℓp f with hLdef
  set m := ∫ p, aL p.1 p.2 * M p.1 ∂P with hm
  obtain ⟨ω₀, hω₀⟩ := hC.exists
  have hm0 : 0 ≤ m := integral_nonneg fun p => mul_nonneg (hω₀.ha _ _) (hM _)
  have hH0 : 0 ≤ H := hω₀.hH
  have hαlam : 0 < α * lam := by linarith
  have hlam : 0 < lam := pos_of_mul_pos_right hαlam hα.le
  have hrec' : ∀ t, a (t + 1) = fun ω => r • a t ω - α • η t ω := fun t => funext (hrec t)
  -- adaptedness and square integrability
  have hadapt : ∀ t, StronglyMeasurable[ℱ t] (a t) := by
    intro t
    induction t with
    | zero => exact ha0m
    | succ t ih =>
      rw [hrec' t]
      exact ((ih.mono (ℱ.mono t.le_succ)).const_smul r).sub ((hηm t).const_smul α)
  have hL2 : ∀ t, MemLp (a t) 2 μ := by
    intro t
    induction t with
    | zero => exact ha0L
    | succ t ih => rw [hrec' t]; exact (ih.const_smul r).sub ((hηL t).const_smul α)
  have hmeas : ∀ t, AEMeasurable (a t) μ := fun t =>
    ((hadapt t).mono (ℱ.le t)).measurable.aemeasurable
  -- orthogonality of the past and the innovations
  have horth : ∀ i k, i ≤ k → ∫ ω, ⟪a i ω, η k ω⟫ ∂μ = 0 := by
    intro i k hik
    have h := integral_inner_centered (ℱ.le k) (hL2 i)
      (((hadapt i).mono (ℱ.mono hik)).aestronglyMeasurable) (hηL k) (μ := μ)
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hmart k] with ω hω
    rw [hω, Pi.zero_apply, sub_zero]
  -- common second moment
  set V := ∫ ω, ‖a 0 ω‖ ^ 2 ∂μ with hVdef
  have hnorm : ∀ t, ∫ ω, ‖a t ω‖ ^ 2 ∂μ = V := by
    intro t
    have hφ : AEStronglyMeasurable (fun x : E => ‖x‖ ^ 2) (μ.map (a t)) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    exact (integral_comp_eq_of_map_eq (hmeas t) (hmeas 0) (hlaw t) hφ).1
  -- covariance recursion
  have hcov_le : ∀ i k, ∫ ω, ⟪a i ω, a (i + k) ω⟫ ∂μ = r ^ k * V := by
    intro i k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul, real_inner_self_eq_norm_sq]; exact hnorm i
    | succ k ih =>
      rw [← add_assoc, hrec' (i + k)]
      simp only [inner_sub_right, real_inner_smul_right]
      rw [integral_sub ((integrable_inner_of_memLp (hL2 i) (hL2 (i + k))).const_mul r)
        ((integrable_inner_of_memLp (hL2 i) (hηL (i + k))).const_mul α),
        integral_const_mul, integral_const_mul, ih, horth i (i + k) (by omega)]
      ring
  have hcov : ∀ i ≤ T, ∀ j ≤ T,
      ∫ ω, ⟪a i ω, a j ω⟫ ∂μ = V * r ^ (Int.natAbs ((i : ℤ) - j)) := by
    intro i _ j _
    rcases le_total i j with hij | hij
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [hcov_le, show Int.natAbs ((i : ℤ) - (i + k : ℕ)) = k by omega]; ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hsymm : (fun ω => ⟪a (j + k) ω, a j ω⟫) = fun ω => ⟪a j ω, a (j + k) ω⟫ :=
        funext fun ω => real_inner_comm (a j ω) (a (j + k) ω)
      rw [hsymm, hcov_le, show Int.natAbs (((j + k : ℕ) : ℤ) - j) = k by omega]; ring
  -- stationary variance
  have hVeq : V * (1 - r ^ 2) = α ^ 2 * (σ ^ 2 / b₀) := by
    have h1 := hnorm 1
    rw [hrec' 0] at h1
    simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right] at h1
    have i1 : Integrable (fun ω => r ^ 2 * ‖a 0 ω‖ ^ 2) μ :=
      (integrable_norm_sq_of_memLp (hL2 0)).const_mul _
    have i2 : Integrable (fun ω => 2 * (α * (r * ⟪a 0 ω, η 0 ω⟫))) μ :=
      ((integrable_inner_of_memLp (hL2 0) (hηL 0)).const_mul r |>.const_mul α).const_mul 2
    have i3 : Integrable (fun ω => α ^ 2 * ‖η 0 ω‖ ^ 2) μ :=
      (integrable_norm_sq_of_memLp (hηL 0)).const_mul _
    have i12 : Integrable (fun ω => r ^ 2 * ‖a 0 ω‖ ^ 2 - 2 * (α * (r * ⟪a 0 ω, η 0 ω⟫))) μ :=
      i1.sub i2
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, horth 0 0 le_rfl, hηvar 0]
      at h1
    linarith
  have hV : V = α * σ ^ 2 / (b₀ * lam * (2 - α * lam)) := by
    have h1r : 1 - r ^ 2 = α * lam * (2 - α * lam) := by rw [hr]; ring
    have h2 : 0 < 2 - α * lam := by linarith
    rw [h1r] at hVeq
    field_simp at hVeq ⊢
    nlinarith [hVeq]
  -- expected potential
  obtain ⟨hci, hcE⟩ := expected_two_histMin_correlated β (fun _ => wbar)
    (fun t _ => hL2 t) (fun t _ => hcent t) hcov (μ := μ)
  rw [histMin_const] at hcE
  -- expected objective lag vanishes
  have htrans : ∀ t, ∫ ω, L (wbar + a t ω) ∂μ = ∫ ω, L (wbar + a 0 ω) ∂μ := by
    intro t
    have hφ : AEStronglyMeasurable (fun x => L (wbar + x)) (μ.map (a t)) := by
      rw [hlaw t]; exact hLm
    exact (integral_comp_eq_of_map_eq (hmeas t) (hmeas 0) (hlaw t) hφ).1
  have hmemT : ∀ t ∈ range (T + 1), t ≤ T := fun t ht => Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hp : ∀ ω, objLag β L (fun t => wbar + a t ω) T
      = ∑ t ∈ range (T + 1), weight β T t * L (wbar + a t ω) - L (wbar + a T ω) := by
    intro ω; rw [objLag_eq]
  have hsumI : Integrable (fun ω => ∑ t ∈ range (T + 1), weight β T t * L (wbar + a t ω)) μ :=
    integrable_finsetSum _ fun t ht => (hLint t (hmemT t ht)).const_mul _
  have hpI : Integrable (fun ω => objLag β L (fun t => wbar + a t ω) T) μ := by
    simp_rw [hp]; exact hsumI.sub (hLint T le_rfl)
  have hpE : ∫ ω, objLag β L (fun t => wbar + a t ω) T ∂μ = 0 := by
    simp_rw [hp]
    rw [integral_sub hsumI (hLint T le_rfl), integral_finsetSum _ fun t ht =>
      (hLint t (hmemT t ht)).const_mul _, htrans T]
    simp_rw [integral_const_mul, htrans]
    rw [← sum_mul, weight_sum, one_mul, sub_self]
  have hb : 0 ≤ H * su ^ 2 + m := by positivity
  have hsand := expected_benefit_of_sandwich hXint hci hpI hb
    (a := μc * sl ^ 2 - m) (lo := ∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ)
    (hi := ∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ) (pl := 0) (pu := 0)
    (hC.mono fun _ h => (predictive_benefit hβ0.le hβ1.le h).1)
    (hC.mono fun _ h => (predictive_benefit hβ0.le hβ1.le h).2) le_rfl le_rfl hpE.ge hpE.le
  have hsplit : max (μc * sl ^ 2 - m) 0 - max (-(μc * sl ^ 2 - m)) 0 = μc * sl ^ 2 - m := by
    rcases le_total (μc * sl ^ 2 - m) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hEc : ∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ
      = α * σ ^ 2 / (b₀ * lam * (2 - α * lam)) * (1 - chiStar β r T) / 2 := by
    rw [← hV]; linarith
  obtain ⟨hlo, hup⟩ := hsand
  have e1 : max (μc * sl ^ 2 - m) 0 * ∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ - 0
      - max (-(μc * sl ^ 2 - m)) 0 * ∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ
      = (μc * sl ^ 2 - m) * ∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ := by
    linear_combination (∫ ω, histMin β (fun t => wbar + a t ω) T ∂μ) * hsplit
  rw [e1, hEc] at hlo
  rw [hEc] at hup
  have h2 : 0 < 2 - α * lam := by linarith
  constructor
  · calc _ = (μc * sl ^ 2 - m) * (α * σ ^ 2 / (b₀ * lam * (2 - α * lam))
          * (1 - chiStar β r T) / 2) := by field_simp
      _ ≤ _ := hlo
  · calc _ ≤ _ := hup
      _ = _ := by field_simp; ring

end

end EMA
