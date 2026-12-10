/-
`thm:historical_learning`, third paragraph (`eq:explicit_predictive_benefit`).

The training randomness is a probability space `(Ω, m₀, μ)` with filtration `ℱ`, and the
history is `w_t(ω) = online (w₀ ω) α (u · ω) t` as in `thm:explicit_history`. The measure `ν`,
the loss, the model and the constants `a, M, μ, H, s̲, s̄` are deterministic ("`ν` and `m_ν`
satisfy these conditions with deterministic constants"), and the two-sided comparison conditions
hold for every realised history. `E p_T(ν)` is bounded by deterministic `p̲_T ≤ E p_T(ν) ≤ p̄_T`.

* `expected_benefit_of_sandwich` : the generic step "take expectations in
  `eq:predictive_benefit`, split `μs̲² - m_ν = (·)_+ - (·)_-` and insert bounds on `E c_T`".
* `explicit_predictive_benefit` : `eq:explicit_predictive_benefit` under the hypotheses of
  `thm:explicit_history`.
-/
import EMA.Generalization.HistoricalLearning
import EMA.Geometry.StochasticHistory

namespace EMA

open MeasureTheory Finset Real

noncomputable section

variable {Ω E X Y F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **`thm:historical_learning`, `eq:explicit_predictive_benefit`.**

Hypotheses: those of `thm:explicit_history` (`EMA.explicit_history`, verbatim); a horizon
`T ≥ 1` with the root `θ = θ_T`; deterministic `ν, ℓp, f, J, M ≥ 0, a, μ, H, s̲, s̄` such that the
two-sided comparison conditions hold for every realised history (`hC`); integrability of
`ω ↦ 𝓛_ν(w_T) - 𝓛_ν(w̃_T)` and of `ω ↦ p_T(ν)`; `p̲_T ≤ E p_T(ν) ≤ p̄_T`; and `ς_t² ≤
E tr Cov(u_t | 𝓕_t)` for all `t` (the lower estimate of `eq:explicit_history`). Conclusion: both
lines of `eq:explicit_predictive_benefit`, with `m_ν = ∫ a M dν`, `(x)_+ = max x 0`,
`‖E[u_t|𝓕_t]‖_{L²} = (E‖E[u_t|𝓕_t]‖²)^{1/2}`, and `(K_T)_{ij} = histKernel β T i j`. -/
theorem explicit_predictive_benefit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W)
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖)
    -- horizon and spectral root `θ_T`
    {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0)
    -- deterministic comparison data, valid for every realised history
    (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F)
    (J : X → E → E →L[ℝ] F) (M : X → ℝ) (hM : ∀ x, 0 ≤ M x) (a : X → Y → ℝ)
    {μc H sl su : ℝ}
    (hC : ∀ ω, ComparisonConditions β ν ℓp gl f J M a μc H sl su
      (online (w₀ ω) α fun t => u t ω) T)
    (hXint : Integrable (fun ω => predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
      - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) μ)
    (hpint : Integrable (fun ω => objLag β (predRisk ν ℓp f)
      (online (w₀ ω) α fun t => u t ω) T) μ)
    {pl pu : ℝ}
    (hpl : pl ≤ ∫ ω, objLag β (predRisk ν ℓp f) (online (w₀ ω) α fun t => u t ω) T ∂μ)
    (hpu : ∫ ω, objLag β (predRisk ν ℓp f) (online (w₀ ω) α fun t => u t ω) T ∂μ ≤ pu)
    (ς : ℕ → ℝ)
    (hς : ∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) :
    max (μc * sl ^ 2 - ∫ p, a p.1 p.2 * M p.1 ∂ν) 0
          * ((1 - β) / 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2) - pu
        - max (∫ p, a p.1 p.2 * M p.1 ∂ν - μc * sl ^ 2) 0 / 2
          * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)
      ≤ ∫ ω, (predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
          - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) ∂μ ∧
    ∫ ω, (predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
          - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) ∂μ
      ≤ (H * su ^ 2 + ∫ p, a p.1 p.2 * M p.1 ∂ν) / 2
          * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)
        - pl := by
  have hEH := explicit_history (μ := μ) ℱ hβ0 hβ1 hα w₀ hadapt W hW hiter hG hg hgL σ hvar s hs
    A hA hupd κ hκ hsens
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  have hci := integrable_cT (μ := μ) hβ0.ne' w₀ α hu T
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  set m := ∫ p, a p.1 p.2 * M p.1 ∂ν with hm
  have hm0 : 0 ≤ m := integral_nonneg fun p => mul_nonneg ((hC (Classical.arbitrary Ω)).ha _ _)
    (hM _)
  have hH0 : 0 ≤ H := (hC (Classical.arbitrary Ω)).hH
  have hb : 0 ≤ H * su ^ 2 + m := by positivity
  set B := min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2) with hB
  have hhi := hEH.1 T hT θ hθ hroot
  have hlo := hEH.2.2.1 ς hς T
  have hsand := expected_benefit_of_sandwich hXint hci hpint hb
    (a := μc * sl ^ 2 - m) (lo := (1 - β) / 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2)
    (hi := 1 / 2 * B) (pl := pl) (pu := pu)
    (fun ω => (predictive_benefit hβ0.le hβ1.le (hC ω)).1)
    (fun ω => (predictive_benefit hβ0.le hβ1.le (hC ω)).2) hlo hhi hpl hpu
  have e1 : max (-(μc * sl ^ 2 - m)) 0 = max (m - μc * sl ^ 2) 0 := by ring_nf
  rw [e1] at hsand
  constructor
  · have := hsand.1; linarith
  · have := hsand.2; linarith

end

end EMA
