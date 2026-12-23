/-
Variational characterization of EMA for a general schedule `β : ℕ → ℝ`
(appendix A, `prop:moving_quadratic_potential`) and supporting identities.
-/
import EMA.Auxiliary.Quadratic
import EMA.Tracking.Expansion

namespace EMA

open Finset

noncomputable section

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `w̃_{t+1} - w̃_t = -(1 - β_t)(w̃_t - w_{t+1})`. -/
lemma ema_succ_sub (β : ℕ → ℝ) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) - ema β w t = -(1 - β t) • (ema β w t - w (t + 1)) := by
  rw [ema_succ]; module

/-- `w̃_t - w_{t+1} = ∑_{s=0}^t α_s β_{s:t} u_s`. -/
theorem ema_sub_online_succ (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) t - online w₀ α u (t + 1)
      = ∑ s ∈ range (t + 1), (α s * retProd β s t) • u s := by
  have h := lag_online_eq β w₀ α u t
  simp only [lag] at h
  rw [online_succ, sum_range_succ, retProd_self, mul_one, ← h]
  abel

/-- `eq:ema_increment`: `w̃_{t+1} - w̃_t = -((1 - β_t) / β_t) (w̃_{t+1} - w_{t+1})`. -/
theorem ema_increment {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) - ema β w t = -((1 - β t) / β t) • lag β w (t + 1) := by
  rw [ema_succ_sub, lag_succ, smul_smul]
  congr 1
  field_simp [hβ t]

/-- Span clause: `w̃_{t+1} - w̃_t ∈ span{u_0, …, u_t}`. -/
theorem ema_increment_mem_span (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) (t + 1) - ema β (online w₀ α u) t
      ∈ Submodule.span ℝ (u '' Set.Iic t) := by
  rw [ema_succ_sub, ema_sub_online_succ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨s, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (mem_range.mp hs)), rfl⟩

/-- Mutual inverse maps between update sequences and tracking-error sequences with `e_0 = 0`. -/
theorem tracking_mutual_inverse {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) {α : ℕ → ℝ} (hα : ∀ t, α t ≠ 0)
    (w₀ : E) :
    (∀ u : ℕ → E, lag β (online w₀ α u) 0 = 0) ∧
    (∀ u : ℕ → E, (fun t => (α t)⁻¹ • ((β t)⁻¹ • lag β (online w₀ α u) (t + 1)
        - lag β (online w₀ α u) t)) = u) ∧
    (∀ e : ℕ → E, e 0 = 0 →
      lag β (online w₀ α (fun t => (α t)⁻¹ • ((β t)⁻¹ • e (t + 1) - e t))) = e) := by
  refine ⟨fun u => lag_zero _ _, fun u => ?_, fun e he => ?_⟩
  · funext t
    rw [← tracking_inverse hβ, smul_smul, inv_mul_cancel₀ (hα t), one_smul]
  · funext t
    induction t with
    | zero => rw [lag_zero, he]
    | succ t ih =>
      rw [lag_online_succ, ih, smul_smul, mul_inv_cancel₀ (hα t), one_smul]
      have : e t + ((β t)⁻¹ • e (t + 1) - e t) = (β t)⁻¹ • e (t + 1) := by abel
      rw [this, smul_smul, mul_inv_cancel₀ (hβ t), one_smul]

end VectorSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Id" => ContinuousLinearMap.id ℝ E

/-- `∇φ_t(z; H) = H (z - w_{t+1})` for symmetric `H`. -/
theorem gradient_phi [CompleteSpace E] {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (t : ℕ) (z : E) : gradient (phi H w t) z = H (z - w (t + 1)) :=
  gradient_quadPot hH _ z

/-- `w̃_{t+1} - w̃_t = -(1 - β_t) ∇φ_t(w̃_t)` (first equality of `eq:effective_update`). -/
theorem ema_increment_eq_neg_gradient [CompleteSpace E] (β : ℕ → ℝ) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) - ema β w t = -(1 - β t) • gradient (phi Id w t) (ema β w t) := by
  rw [gradient_phi isSymmetric_id, ema_succ_sub]
  rfl

/-- Algebraic identity behind the completed square:
`‖γ b + (1-γ) a‖² + γ(1-γ)‖a - b‖² = (1-γ)‖a‖² + γ‖b‖²`. -/
lemma norm_convex_comb_sq (γ : ℝ) (a b : E) :
    ‖γ • b + (1 - γ) • a‖ ^ 2 + γ * (1 - γ) * ‖a - b‖ ^ 2
      = (1 - γ) * ‖a‖ ^ 2 + γ * ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real,
    real_inner_comm a b]
  ring

/-- Completed square for the proximal objective (`β_t ≠ 1`). -/
theorem ema_proximal_eq {β : ℕ → ℝ} (hβ1 : ∀ t, β t ≠ 1) (w : ℕ → E) (t : ℕ) (z : E) :
    phi Id w t z + β t / (2 * (1 - β t)) * ‖z - ema β w t‖ ^ 2
      = ‖z - ema β w (t + 1)‖ ^ 2 / (2 * (1 - β t)) + β t * phi Id w t (ema β w t) := by
  have h1 : (1 - β t) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hβ1 t))
  have hz : z - ema β w (t + 1) = β t • (z - ema β w t) + (1 - β t) • (z - w (t + 1)) := by
    rw [ema_succ]; module
  have key := norm_convex_comb_sq (β t) (z - w (t + 1)) (z - ema β w t)
  rw [← hz, show z - w (t + 1) - (z - ema β w t) = ema β w t - w (t + 1) by abel] at key
  simp only [phi, quadPot_id]
  field_simp
  linear_combination (-1 : ℝ) * key

/-- **`prop:moving_quadratic_potential`** (appendix A, general schedule `β_t ∈ (0, 1)`). -/
theorem moving_quadratic_potential [CompleteSpace E] {β : ℕ → ℝ} (_hβ0 : ∀ t, 0 < β t)
    (hβ1 : ∀ t, β t < 1) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) (t + 1) - ema β (online w₀ α u) t
        = -(1 - β t) • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t) ∧
    -(1 - β t) • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t)
        = -(1 - β t) • ∑ s ∈ range (t + 1), (α s * retProd β s t) • u s ∧
    {z : E | ∀ y : E,
        phi Id (online w₀ α u) t z + β t / (2 * (1 - β t)) * ‖z - ema β (online w₀ α u) t‖ ^ 2
          ≤ phi Id (online w₀ α u) t y
            + β t / (2 * (1 - β t)) * ‖y - ema β (online w₀ α u) t‖ ^ 2}
      = {ema β (online w₀ α u) (t + 1)} := by
  have hbt := hβ1 t
  refine ⟨ema_increment_eq_neg_gradient β _ t, ?_, ?_⟩
  · rw [← ema_increment_eq_neg_gradient, ema_succ_sub, ema_sub_online_succ]
  · have hpos : 0 < 2 * (1 - β t) := by linarith
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ema_proximal_eq (fun s => (hβ1 s).ne)]
    set D := ema β (online w₀ α u) (t + 1)
    constructor
    · intro h
      have h' := h D
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, zero_add] at h'
      have h1 : ‖z - D‖ ^ 2 ≤ 0 := by
        by_contra hc
        have := div_pos (lt_of_not_ge hc) hpos
        linarith
      have : ‖z - D‖ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp
        (le_antisymm h1 (sq_nonneg _))
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    · rintro rfl y
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, zero_add]
      have : 0 ≤ ‖y - D‖ ^ 2 / (2 * (1 - β t)) := div_nonneg (sq_nonneg _) hpos.le
      linarith

theorem norm_ema_increment {β : ℕ → ℝ} (hβ0 : ∀ t, 0 < β t) (hβ1 : ∀ t, β t ≤ 1)
    (w : ℕ → E) (t : ℕ) :
    ‖ema β w (t + 1) - ema β w t‖ = ((1 - β t) / β t) * ‖lag β w (t + 1)‖ := by
  have hbt := hβ1 t
  rw [ema_increment (fun s => (hβ0 s).ne'), norm_smul, norm_neg, Real.norm_of_nonneg]
  exact div_nonneg (by linarith) (hβ0 t).le

/-- `eq:potential_shift`: `φ_t(z;H) - φ_{t-1}(z;H) = α_t u_tᵀ H (z - w_t) + (α_t²/2) u_tᵀ H u_t`. -/
theorem phi_shift {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) (t : ℕ) (z : E) :
    phi H (online w₀ α u) t z - quadPot H (online w₀ α u t) z
      = α t * inner ℝ (u t) (H (z - online w₀ α u t))
        + (α t ^ 2 / 2) * inner ℝ (u t) (H (u t)) := by
  rw [phi, online_succ, quadPot_sub_center hH, inner_smul_left, map_smul, inner_smul_right,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- Gradient shift: `∇φ_t(z;H) - ∇φ_{t-1}(z;H) = α_t H u_t`. -/
theorem gradient_phi_shift [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) (z : E) :
    gradient (phi H (online w₀ α u) t) z - gradient (quadPot H (online w₀ α u t)) z
      = α t • H (u t) := by
  rw [gradient_phi hH, gradient_quadPot hH, online_succ, ← map_sub, ← map_smul]
  congr 1; abel

theorem gradient_phi_ema_succ [CompleteSpace E] (β : ℕ → ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (t : ℕ) :
    gradient (phi Id (online w₀ α u) (t + 1)) (ema β (online w₀ α u) (t + 1))
      = β t • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t)
        + α (t + 1) • u (t + 1) := by
  simp only [gradient_phi isSymmetric_id, ContinuousLinearMap.id_apply]
  rw [online_succ _ _ _ (t + 1), ema_succ]
  module

/-- `eq:fixed_center_contraction`: `φ_t(w̃_{t+1}; H) = β_t² φ_t(w̃_t; H)`. -/
theorem fixed_center_contraction (β : ℕ → ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (t : ℕ) :
    phi H w t (ema β w (t + 1)) = β t ^ 2 * phi H w t (ema β w t) := by
  unfold phi
  apply quadPot_of_sub_eq
  have := lag_succ β w t
  simpa [lag] using this

/-- `eq:potential_tracking`: for `β_t ≠ 0`,
`φ_t(w̃_t) = ‖w̃_{t+1} - w_{t+1}‖² / (2 β_t²) = φ_t(w̃_{t+1}) / β_t²`. -/
theorem potential_tracking {β : ℕ → ℝ} (hβ : ∀ t, β t ≠ 0) (w : ℕ → E) (t : ℕ) :
    phi Id w t (ema β w t) = ‖lag β w (t + 1)‖ ^ 2 / (2 * β t ^ 2) ∧
    phi Id w t (ema β w t) = phi Id w t (ema β w (t + 1)) / β t ^ 2 := by
  have hbt : β t ≠ 0 := hβ t
  have hc := fixed_center_contraction β Id w t
  have hb : β t ^ 2 ≠ 0 := pow_ne_zero 2 hbt
  constructor
  · have : phi Id w t (ema β w (t + 1)) = (1 / 2) * ‖lag β w (t + 1)‖ ^ 2 := by
      simp [phi, quadPot_id, lag]
    rw [this] at hc
    field_simp [hbt, hb]
    linarith
  · rw [hc]; field_simp [hbt, hb]

end InnerProduct

end

end EMA
