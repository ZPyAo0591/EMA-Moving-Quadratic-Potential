/-
Martingale second moment (appendix E, `lem:martingale_moments`, first display
`eq:martingale_isometry`).

Setting: finite measure space, filtration `ℱ : Filtration ℕ m₀`, `E` a complete real inner
product space (paper: `ℝ^d`; the statement is dimension-free). The paper's finite martingale
`(n_j)_{j=0}^T` is encoded by hypotheses for indices `≤ T` only:
`n_j` is `ℱ_j`-strongly measurable for `j ≤ T` and `E[n_j | ℱ_i] = n_i` a.e. for `i ≤ j ≤ T`.

* `martingale_memLp` : conditional Jensen, `E‖n_T‖² < ∞ ⇒ E‖n_j‖² < ∞` for `j ≤ T`.
* `martingale_isometry` : `eq:martingale_isometry`.
* `martingale_isometry_of_martingale` : the same for a Mathlib `Martingale`.

The concentration display `eq:martingale_maximal_concentration` (Pinelis 1994, Thm 3.5) is not
formalized; see `reports/mathematical_issues.md`.
-/
import EMA.Auxiliary.ConditionalMoments

namespace EMA

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Conditional Jensen: every `n_j`, `j ≤ T`, is square integrable. -/
theorem martingale_memLp [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    {n : ℕ → Ω → E} {T : ℕ} (hmart : ∀ i j, i ≤ j → j ≤ T → μ[n j | ℱ i] =ᵐ[μ] n i)
    (hT : MemLp (n T) 2 μ) {j : ℕ} (hj : j ≤ T) : MemLp (n j) 2 μ :=
  (hT.condExp (m := ℱ j) (by norm_num)).ae_eq (hmart j T hj le_rfl)

/-- `eq:martingale_isometry`: for a martingale `(n_j)_{j=0}^T` with `n_0 = 0` and
`E‖n_T‖² < ∞`, `E‖n_T‖² = ∑_{j=0}^{T-1} E‖n_{j+1} - n_j‖²`. -/
theorem martingale_isometry [IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m₀)
    {n : ℕ → Ω → E} {T : ℕ} (hadapt : ∀ j ≤ T, StronglyMeasurable[ℱ j] (n j))
    (hmart : ∀ i j, i ≤ j → j ≤ T → μ[n j | ℱ i] =ᵐ[μ] n i) (h0 : n 0 =ᵐ[μ] 0)
    (hT : MemLp (n T) 2 μ) :
    ∫ ω, ‖n T ω‖ ^ 2 ∂μ = ∑ j ∈ range T, ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ := by
  have hL : ∀ j ≤ T, MemLp (n j) 2 μ := fun j hj => martingale_memLp ℱ hmart hT hj
  -- one step: `E‖n_{j+1}‖² = E‖n_j‖² + E‖n_{j+1} - n_j‖²`
  have hstep : ∀ j, j + 1 ≤ T → ∫ ω, ‖n (j + 1) ω‖ ^ 2 ∂μ
      = ∫ ω, ‖n j ω‖ ^ 2 ∂μ + ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ := by
    intro j hj
    have hZ := hL j (by omega)
    have hx := hL (j + 1) hj
    have hD : MemLp (fun ω => n (j + 1) ω - n j ω) 2 μ := hx.sub hZ
    have hpt : (fun ω => ‖n (j + 1) ω‖ ^ 2) =
        fun ω => (‖n j ω‖ ^ 2 + ‖n (j + 1) ω - n j ω‖ ^ 2) + 2 * ⟪n j ω, n (j + 1) ω - n j ω⟫ := by
      funext ω
      have : n (j + 1) ω = n j ω + (n (j + 1) ω - n j ω) := by abel
      conv_lhs => rw [this]
      rw [norm_add_sq_real]
      ring
    have hcross : ∫ ω, ⟪n j ω, n (j + 1) ω - n j ω⟫ ∂μ = 0 := by
      have hc : (fun ω => ⟪n j ω, n (j + 1) ω - n j ω⟫) =ᵐ[μ]
          fun ω => ⟪n j ω, n (j + 1) ω - μ[n (j + 1) | ℱ j] ω⟫ := by
        filter_upwards [hmart j (j + 1) (by omega) hj] with ω hω
        rw [hω]
      rw [integral_congr_ae hc]
      exact integral_inner_centered (ℱ.le j) hZ ((hadapt j (by omega)).aestronglyMeasurable) hx
    have i1 := integrable_norm_sq_of_memLp hZ
    have i2 := integrable_norm_sq_of_memLp hD
    have i12 : Integrable (fun ω => ‖n j ω‖ ^ 2 + ‖n (j + 1) ω - n j ω‖ ^ 2) μ := i1.add i2
    rw [hpt, integral_add i12 ((integrable_inner_of_memLp hZ hD).const_mul 2), integral_add i1 i2,
      integral_const_mul, hcross]
    ring
  have hzero : ∫ ω, ‖n 0 ω‖ ^ 2 ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with ω hω
    simp [hω]
  -- telescoping
  have key : ∀ k ≤ T, ∫ ω, ‖n k ω‖ ^ 2 ∂μ = ∑ j ∈ range k, ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ := by
    intro k
    induction k with
    | zero => intro _; simpa using hzero
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (by omega), sum_range_succ]
  exact key T le_rfl

/-- `eq:martingale_isometry` for a Mathlib martingale (indexed by all of `ℕ`). -/
theorem martingale_isometry_of_martingale [IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m₀) {n : ℕ → Ω → E} (hn : Martingale n ℱ μ)
    (h0 : n 0 =ᵐ[μ] 0) {T : ℕ} (hT : MemLp (n T) 2 μ) :
    ∫ ω, ‖n T ω‖ ^ 2 ∂μ = ∑ j ∈ range T, ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ :=
  martingale_isometry ℱ (fun j _ => hn.1 j) (fun i j hij _ => hn.2 i j hij) h0 hT

end

end EMA
