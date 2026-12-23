/-
Corollary D.2, expected risk comparison (`eq:explicit_predictive_benefit`) for general schedules
`β : ℕ → ℝ`.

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

/-- **Corollary D.2, `eq:explicit_predictive_benefit`** for general schedules `β_t ∈ (0, 1)`. -/
theorem explicit_predictive_benefit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W)
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t, u t =ᵐ[μ] fun ω => A t (s t ω, g t ω))
    (κ : ℕ → ℝ) (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T)
    (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F)
    (J : X → E → E →L[ℝ] F) (M : X → ℝ) (hM : ∀ x, 0 ≤ M x) (a : X → Y → ℝ)
    {μc H sl su : ℝ}
    (hC : ∀ᵐ ω ∂μ, ComparisonConditions β ν ℓp gl f J M a μc H sl su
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
          * ((1 / 2 : ℝ) * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ς t ^ 2) - pu
        - max (∫ p, a p.1 p.2 * M p.1 ∂ν - μc * sl ^ 2) 0
          * min (min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
            ((specUpper β T hT * G ^ 2 / 2)
              * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)
      ≤ ∫ ω, (predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
          - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) ∂μ ∧
    ∫ ω, (predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
          - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) ∂μ
      ≤ (H * su ^ 2 + ∫ p, a p.1 p.2 * M p.1 ∂ν)
          * min (min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
            ((specUpper β T hT * G ^ 2 / 2)
              * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)
        - pl := by
  have hEH := explicit_history (μ := μ) ℱ hβ0 hβ1 hα w₀ hadapt W hW hiter hG hg hgL σ hvar s hs
    A hA hupd κ hκ hsens
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  have hci := integrable_cT (μ := μ) (fun t => (hβ0 t).ne') w₀ α hu T
  obtain ⟨ω₀, hω₀⟩ := hC.exists
  set m := ∫ p, a p.1 p.2 * M p.1 ∂ν with hm
  have hm0 : 0 ≤ m := integral_nonneg fun p => mul_nonneg (hω₀.ha _ _) (hM _)
  have hH0 : 0 ≤ H := hω₀.hH
  have hb : 0 ≤ H * su ^ 2 + m := by positivity
  set B := min (min ((D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2))
            ((specUpper β T hT * G ^ 2 / 2)
              * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T))
          (1 / 2 * (√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2) with hB
  have hhi := hEH.1 T hT
  have hlo := hEH.2.2.1 ς hς T
  have hsand := expected_benefit_of_sandwich hXint hci hpint hb
    (a := μc * sl ^ 2 - m)
    (lo := (1 / 2 : ℝ) * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ς t ^ 2)
    (hi := B) (pl := pl) (pu := pu)
    (hC.mono fun _ h => (predictive_benefit (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) h).1)
    (hC.mono fun _ h => (predictive_benefit (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) h).2)
    hlo hhi hpl hpu
  have e1 : max (-(μc * sl ^ 2 - m)) 0 = max (m - μc * sl ^ 2) 0 := by ring_nf
  rw [e1] at hsand
  exact hsand

end

end EMA
