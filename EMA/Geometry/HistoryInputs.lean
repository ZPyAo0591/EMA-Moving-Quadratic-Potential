/-
Deterministic (pathwise) facts used in the proof of `thm:explicit_history` (appendix C)
for a general deterministic schedule `β : ℕ → ℝ`.

* `kernel_quadratic_vec`, `kernel_form_nonneg`, `kernel_minkowski` : vector triangular
  representation and Minkowski inequality for the kernel seminorm.
* `maUpdate`, `ma_lag`, `ma_lag_cancel`, `ma_update_norm_le`, `ma_histCov` : moving-average
  updates `u_t = ε_t - β_{t-1} ε_{t-1}` attaining `eq:geometry_noise_lower`.
* `histMin_le_domain`, `histMin_sq_le`, `histMin_spectral_le` : pathwise upper bounds on `c_T`.
* `prediction_aligned_step` : prediction-memory bound via the kernel sum.
-/
import EMA.Geometry.KernelFactors
import EMA.Geometry.PredictionDiversity

namespace EMA

open Finset Filter Topology Real

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector triangular representation of the kernel form (`β_t ≠ 0`). -/
theorem kernel_quadratic_vec {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (a : ℕ → E) (T : ℕ) :
    ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j)
      = ∑ s ∈ range T, lagWeight β T s * ‖∑ i ∈ range (s + 1), retProd β i (s + 1) • a i‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    set L := ∑ i ∈ range (T + 1), retProd β i (T + 1) • a i
    have hR : ∑ s ∈ range (T + 1), lagWeight β (T + 1) s *
          ‖∑ i ∈ range (s + 1), retProd β i (s + 1) • a i‖ ^ 2
        = β T * ∑ s ∈ range T, lagWeight β T s *
            ‖∑ i ∈ range (s + 1), retProd β i (s + 1) • a i‖ ^ 2
          + (1 - β T) / β T * ‖L‖ ^ 2 := by
      rw [sum_range_succ, lagWeight_last, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [lagWeight_succ β (mem_range.mp hs)]
      ring
    have hK : ∀ i ∈ range (T + 1), ∀ j ∈ range (T + 1),
        histKernel β (T + 1) i j * inner ℝ (a i) (a j)
          = β T * (histKernel β T i j * inner ℝ (a i) (a j))
            + (1 - β T) / β T
              * inner ℝ (retProd β i (T + 1) • a i) (retProd β j (T + 1) • a j) := by
      intro i hi j hj
      rw [histKernel_succ hβ (Nat.lt_succ_iff.mp (mem_range.mp hi))
        (Nat.lt_succ_iff.mp (mem_range.mp hj)), real_inner_smul_left, real_inner_smul_right]
      ring
    have hL2 : ‖L‖ ^ 2 = ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
        inner ℝ (retProd β i (T + 1) • a i) (retProd β j (T + 1) • a j) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [L, sum_inner, inner_sum]
      rw [sum_comm]
    have hB : ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          histKernel β T i j * inner ℝ (a i) (a j)
        = ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j) := by
      rw [sum_range_succ]
      have h1 : ∑ j ∈ range (T + 1), histKernel β T T j * inner ℝ (a T) (a j) = 0 :=
        sum_eq_zero fun j hj => by
          rw [histKernel_self_right β T j (Nat.lt_succ_iff.mp (mem_range.mp hj)), zero_mul]
      rw [h1, add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_range_succ, histKernel_comm β T i T,
        histKernel_self_right β T i (mem_range.mp hi).le, zero_mul, add_zero]
    calc ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
          histKernel β (T + 1) i j * inner ℝ (a i) (a j)
        = β T * ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1),
            histKernel β T i j * inner ℝ (a i) (a j) + (1 - β T) / β T * ‖L‖ ^ 2 := by
          rw [hL2, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j hj => hK i hi j hj
      _ = _ := by rw [hB, ih, hR]

lemma lagWeight_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1) (T s : ℕ) :
    0 ≤ lagWeight β T s :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr (hβ1 s)) (hβ0 s).le)
    (retProd_nonneg (fun k => (hβ0 k).le) _ _)

/-- Nonnegativity of the vector kernel form (`0 < β_t ≤ 1`). -/
theorem kernel_form_nonneg {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1) (a : ℕ → E)
    (T : ℕ) :
    0 ≤ ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j) := by
  rw [kernel_quadratic_vec (fun t => (hβ0 t).ne')]
  exact sum_nonneg fun s _ => mul_nonneg (lagWeight_nonneg hβ0 hβ1 T s) (sq_nonneg _)

/-- Minkowski for the kernel seminorm `(∑ (K_T)_{ij} ⟪a_i, a_j⟫)^{1/2} = ‖A K_T^{1/2}‖_F`
(`0 < β_t ≤ 1`): the deterministic triangle inequality behind `eq:history_mean_noise`. -/
theorem kernel_minkowski {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1) (a b : ℕ → E)
    (T : ℕ) :
    √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i + b i) (a j + b j))
      ≤ √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (a i) (a j))
        + √(∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j * inner ℝ (b i) (b j)) := by
  have h := kernel_quadratic_vec (fun t => (hβ0 t).ne') (fun i => a i + b i) T
  rw [h, kernel_quadratic_vec (fun t => (hβ0 t).ne') a T,
    kernel_quadratic_vec (fun t => (hβ0 t).ne') b T]
  have e : ∀ s, ∑ i ∈ range (s + 1), retProd β i (s + 1) • (a i + b i)
      = ∑ i ∈ range (s + 1), retProd β i (s + 1) • a i
        + ∑ i ∈ range (s + 1), retProd β i (s + 1) • b i := by
    intro s; rw [← sum_add_distrib]; simp only [smul_add]
  simp only [e]
  exact weighted_minkowski (range T) (lagWeight β T)
    (fun s _ => lagWeight_nonneg hβ0 hβ1 T s)
    (fun s => ∑ i ∈ range (s + 1), retProd β i (s + 1) • a i)
    (fun s => ∑ i ∈ range (s + 1), retProd β i (s + 1) • b i)

/-! ### The moving-average example attaining `eq:geometry_noise_lower` -/

/-- `u_0 = ε_0` and `u_{t+1} = ε_{t+1} - β_t ε_t`. -/
def maUpdate (β : ℕ → ℝ) (ε : ℕ → E) : ℕ → E
  | 0 => ε 0
  | t + 1 => ε (t + 1) - β t • ε t

/-- `w̃_{t+1} - w_{t+1} = α β_t ε_t` for constant `α` (from `eq:tracking_recursion`). -/
theorem ma_lag (β : ℕ → ℝ) (w₀ : E) (α : ℝ) (ε : ℕ → E) (t : ℕ) :
    lag β (online w₀ (fun _ => α) (maUpdate β ε)) (t + 1) = (α * β t) • ε t := by
  induction t with
  | zero =>
    rw [lag_online_succ, lag_zero, zero_add, maUpdate, smul_smul, mul_comm]
  | succ t ih =>
    rw [lag_online_succ, ih, maUpdate]
    module

/-- The conditional-mean part `-β_t ε_t` of `u_{t+1}` cancels the previous lag:
`(w̃_{t+1} - w_{t+1}) + α (-β_t ε_t) = 0`. -/
theorem ma_lag_cancel (β : ℕ → ℝ) (w₀ : E) (α : ℝ) (ε : ℕ → E) (t : ℕ) :
    lag β (online w₀ (fun _ => α) (maUpdate β ε)) (t + 1) + α • (-(β t • ε t)) = 0 := by
  rw [ma_lag]; module

/-- `‖ε_t‖ ≤ G / 2` and `β_t ∈ [0, 1]` imply `‖u_t‖ ≤ G`. -/
theorem ma_update_norm_le {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) {G : ℝ}
    (ε : ℕ → E) (hε : ∀ t, ‖ε t‖ ≤ G / 2) (t : ℕ) : ‖maUpdate β ε t‖ ≤ G := by
  have hG : 0 ≤ G := by linarith [norm_nonneg (ε 0), hε 0]
  cases t with
  | zero =>
    calc ‖maUpdate β ε 0‖ = ‖ε 0‖ := rfl
      _ ≤ G / 2 := hε 0
      _ ≤ G := by linarith
  | succ t =>
    calc ‖maUpdate β ε (t + 1)‖ = ‖ε (t + 1) - β t • ε t‖ := rfl
      _ ≤ ‖ε (t + 1)‖ + ‖β t • ε t‖ := norm_sub_le _ _
      _ = ‖ε (t + 1)‖ + β t * ‖ε t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ0 t)]
      _ ≤ G / 2 + 1 * (G / 2) :=
          add_le_add (hε _) (mul_le_mul (hβ1 t) (hε _) (norm_nonneg _) zero_le_one)
      _ = G := by ring

/-- `Σ_T = α² ∑_{t<T} (1 - β_t) β_{t:T} ε_t ε_tᵀ` for the moving-average updates (`β_t ≠ 0`). -/
theorem ma_histCov {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w₀ : E) (α : ℝ) (ε : ℕ → E) (T : ℕ) :
    histCov β (online w₀ (fun _ => α) (maUpdate β ε)) T
      = (α ^ 2) • ∑ t ∈ range T, ((1 - β t) * retProd β t T) • outer (ε t) := by
  rw [geometry_tracking hβ, smul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [ma_lag, outer_smul, smul_smul, smul_smul]
  congr 1
  unfold lagWeight
  rw [retProd_succ_left β (mem_range.mp ht)]
  have hbt : β t ≠ 0 := hβ t
  calc (1 - β t) / β t * retProd β (t + 1) T * (α * β t) ^ 2
      = α ^ 2 * ((1 - β t) * (β t * retProd β (t + 1) T)) * (β t / β t) := by ring
    _ = α ^ 2 * ((1 - β t) * (β t * retProd β (t + 1) T)) := by rw [div_self hbt, mul_one]

/-! ### Pathwise bounds on `c_T` -/

/-- `c_T ≤ (D² / 4) (1 - ∑_{t≤T} q_{T,t}²)` under `‖w_i - w_j‖ ≤ D` (`i, j ≤ T`, `β_t ∈ [0, 1]`). -/
theorem histMin_le_domain {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (w : ℕ → E)
    (T : ℕ) {D : ℝ} (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    histMin β w T ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) := by
  have h := geometry_domain_trace hβ0 hβ1 w T hD
  linarith

/-- Pathwise form of the second inequality of `eq:explicit_history`:
`c_T² ≤ (D² / 4)(1 - ∑_{t≤T} q_{T,t}²) · c_T`. -/
theorem histMin_sq_le {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (w : ℕ → E)
    (T : ℕ) {D : ℝ} (hD : ∀ i ≤ T, ∀ j ≤ T, ‖w i - w j‖ ≤ D) :
    histMin β w T ^ 2
      ≤ (D ^ 2 / 4) * (1 - ∑ t ∈ range (T + 1), weight β T t ^ 2) * histMin β w T := by
  have h := histMin_le_domain hβ0 hβ1 w T hD
  have h0 := histMin_nonneg hβ0 hβ1 w T
  rw [sq]
  exact mul_le_mul_of_nonneg_right h h0

/-- Pathwise spectral term of `eq:explicit_history_upper` (finite-dimensional `E`,
bounded updates `‖u_t‖ ≤ G`):
`c_T ≤ (M_T G² / 2) ∑_{t<T} α_t² (1 - β_t) β_{t:T}`. -/
theorem histMin_spectral_le [FiniteDimensional ℝ E] {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {G : ℝ} (hu : ∀ t, ‖u t‖ ≤ G)
    {T : ℕ} (hT : 1 ≤ T) :
    histMin β (online w₀ α u) T
      ≤ (specUpper β T hT * G ^ 2 / 2)
          * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T := by
  have h1 := histMin_le_energy hβ0 hβ1 w₀ α u hT
  have hsum : ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ‖u t‖ ^ 2
      ≤ G ^ 2 * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hu t) 2
    have h0 : 0 ≤ α t ^ 2 * (1 - β t) * retProd β t T :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hβ1 t).le))
        (retProd_nonneg (fun k => (hβ0 k).le) t T)
    nlinarith
  have hM : 0 ≤ specUpper β T hT / 2 := div_nonneg (specUpper_pos hβ0 hβ1 hT).le zero_le_two
  calc histMin β (online w₀ α u) T
      ≤ (specUpper β T hT / 2)
          * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T * ‖u t‖ ^ 2 := h1
    _ ≤ (specUpper β T hT / 2)
          * (G ^ 2 * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T) :=
        mul_le_mul_of_nonneg_left hsum hM
    _ = (specUpper β T hT * G ^ 2 / 2)
          * ∑ t ∈ range T, α t ^ 2 * (1 - β t) * retProd β t T := by ring

/-- Aligned kernel bound for predictive memory under the global Jacobian condition (`M ≥ 0`),
`α_t ≥ 0`, and `‖u_t‖ ≤ G`:
`‖f(w̃_T) - f̄_T‖ ≤ (M G² / 2) ∑_{i,j<T} α_i α_j (K_T)_{ij}`. -/
theorem prediction_aligned_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t < 1) (w₀ : E) {α : ℕ → ℝ}
    (hα : ∀ t, 0 ≤ α t) {G : ℝ} (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) (T : ℕ)
    {f : E → F} {J : E → E →L[ℝ] F} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z ∈ convexHull ℝ (histSet (online w₀ α u) T),
      HasFDerivWithinAt f (J z) (convexHull ℝ (histSet (online w₀ α u) T)) z)
    (hJ : ∀ a ∈ convexHull ℝ (histSet (online w₀ α u) T),
      ∀ b ∈ convexHull ℝ (histSet (online w₀ α u) T), ‖J a - J b‖ ≤ M * ‖a - b‖) :
    ‖f (ema β (online w₀ α u) T) - predAvg β f (online w₀ α u) T‖
      ≤ (M * G ^ 2 / 2) * ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j := by
  have h1 := (predictive_memory_global (fun t => (hβ0 t).le) (fun t => (hβ1 t).le) _ T hf hJ).1
  have h2 := geometry_aligned_bound hβ0 hβ1 w₀ hα u hu T
  have hc : histMin β (online w₀ α u) T
      ≤ (G ^ 2 / 2) * ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j := by
    linarith
  calc ‖f (ema β (online w₀ α u) T) - predAvg β f (online w₀ α u) T‖
      ≤ M * histMin β (online w₀ α u) T := h1
    _ ≤ M * ((G ^ 2 / 2) * ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j) :=
        mul_le_mul_of_nonneg_left hc hM
    _ = (M * G ^ 2 / 2) * ∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j := by
        ring

end

end EMA
