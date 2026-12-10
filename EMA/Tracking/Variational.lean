/-
Variational characterization of EMA (appendix A, `prop:moving_quadratic_potential`) and the
identities used in its proof.

Notation: `w = online w₀ α u`, `w̃ = ema β w`, `φ_t(z; H) = phi H w t z = quadPot H (w (t+1)) z`,
`φ_t(z) = φ_t(z; I)`. The paper's `φ_{t-1}` (centre `w_t`) is written `quadPot H (w t)`.

* `ema_increment_eq_neg_gradient` : `w̃_{t+1} - w̃_t = -(1-β) ∇φ_t(w̃_t)` (Mathlib `gradient`).
* `ema_sub_online_succ`           : `w̃_t - w_{t+1} = ∑_{s=0}^t α_s β^{t-s} u_s`.
* `ema_proximal_eq`               : completed square for the proximal objective.
* `moving_quadratic_potential`    : **`prop:moving_quadratic_potential`**.
* proof-internal identities: `ema_increment` (`eq:ema_increment`), span membership, the norm
  relation, the telescoped lag sum, the second-order recursion, `phi_shift`
  (`eq:potential_shift`), the gradient shift, `fixed_center_contraction`
  (`eq:fixed_center_contraction`), `potential_tracking` (`eq:potential_tracking`), and the
  mutual inverse property between update and tracking-error sequences (`lem:ema_expansion`).
-/
import EMA.Auxiliary.Quadratic
import EMA.Tracking.Expansion

namespace EMA

open Finset

noncomputable section

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `w̃_{t+1} - w̃_t = (1-β)(w_{t+1} - w̃_t)` for any sequence. -/
lemma ema_succ_sub (β : ℝ) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) - ema β w t = -(1 - β) • (ema β w t - w (t + 1)) := by
  rw [ema_succ]; module

/-- `w̃_t - w_{t+1} = ∑_{s=0}^t α_s β^{t-s} u_s`. -/
theorem ema_sub_online_succ (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) t - online w₀ α u (t + 1)
      = ∑ s ∈ range (t + 1), (α s * β ^ (t - s)) • u s := by
  have h := lag_online_eq β w₀ α u t
  simp only [lag] at h
  rw [online_succ, sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← h]
  abel

/-- `eq:ema_increment`: `w̃_{t+1} - w̃_t = -((1-β)/β) (w̃_{t+1} - w_{t+1})` (`β ≠ 0`). -/
theorem ema_increment {β : ℝ} (hβ : β ≠ 0) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) - ema β w t = -((1 - β) / β) • lag β w (t + 1) := by
  rw [ema_succ_sub, lag_succ, smul_smul]
  congr 1
  field_simp

/-- Span clause: `w̃_{t+1} - w̃_t ∈ span{u_0, …, u_t}`. -/
theorem ema_increment_mem_span (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) (t + 1) - ema β (online w₀ α u) t
      ∈ Submodule.span ℝ (u '' Set.Iic t) := by
  rw [ema_succ_sub, ema_sub_online_succ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨s, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (mem_range.mp hs)), rfl⟩

/-- Telescoped lags: `∑_{t=1}^T (w̃_t - w_t) = β/(1-β) (w_0 - w̃_T)` (`β ≠ 0, 1`). -/
theorem sum_lag_eq {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (w : ℕ → E) (T : ℕ) :
    ∑ t ∈ range T, lag β w (t + 1) = (β / (1 - β)) • (w 0 - ema β w T) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hl : ∀ t, lag β w (t + 1) = -(β / (1 - β)) • (ema β w (t + 1) - ema β w t) := by
    intro t
    rw [ema_increment hβ0, smul_smul]
    have : -(β / (1 - β)) * -((1 - β) / β) = 1 := by field_simp
    rw [this, one_smul]
  simp_rw [hl, ← smul_sum, sum_range_sub (fun t => ema β w t), ema_zero]
  module

/-- Second-order recursion: `w̃_{t+2} - w̃_{t+1} = β (w̃_{t+1} - w̃_t) - (1-β) α_{t+1} u_{t+1}`. -/
theorem ema_second_order (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) (t + 2) - ema β (online w₀ α u) (t + 1)
      = β • (ema β (online w₀ α u) (t + 1) - ema β (online w₀ α u) t)
        - ((1 - β) * α (t + 1)) • u (t + 1) := by
  rw [ema_succ_sub, ema_succ_sub, online_succ _ _ _ (t + 1), ema_succ]
  module

/-- Mutual inverse maps (remark after `eq:tracking_inverse`): for `β ≠ 0` and `α_t ≠ 0`,
the update-to-lag map `u ↦ (w̃_t - w_t)_t` and the map
`e ↦ (α_t⁻¹ (β⁻¹ e_{t+1} - e_t))_t` are mutually inverse between arbitrary update sequences
and tracking-error sequences with `e_0 = 0`. -/
theorem tracking_mutual_inverse {β : ℝ} (hβ : β ≠ 0) {α : ℕ → ℝ} (hα : ∀ t, α t ≠ 0)
    (w₀ : E) :
    (∀ u : ℕ → E, lag β (online w₀ α u) 0 = 0) ∧
    (∀ u : ℕ → E, (fun t => (α t)⁻¹ • (β⁻¹ • lag β (online w₀ α u) (t + 1)
        - lag β (online w₀ α u) t)) = u) ∧
    (∀ e : ℕ → E, e 0 = 0 →
      lag β (online w₀ α (fun t => (α t)⁻¹ • (β⁻¹ • e (t + 1) - e t))) = e) := by
  refine ⟨fun u => lag_zero _ _, fun u => ?_, fun e he => ?_⟩
  · funext t
    rw [← tracking_inverse hβ, smul_smul, inv_mul_cancel₀ (hα t), one_smul]
  · funext t
    induction t with
    | zero => rw [lag_zero, he]
    | succ t ih =>
      rw [lag_online_succ, ih, smul_smul, mul_inv_cancel₀ (hα t), one_smul]
      have : e t + (β⁻¹ • e (t + 1) - e t) = β⁻¹ • e (t + 1) := by abel
      rw [this, smul_smul, mul_inv_cancel₀ hβ, one_smul]

end VectorSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Id" => ContinuousLinearMap.id ℝ E

/-- `∇φ_t(z; H) = H (z - w_{t+1})` for symmetric `H`. -/
theorem gradient_phi [CompleteSpace E] {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (w : ℕ → E) (t : ℕ) (z : E) : gradient (phi H w t) z = H (z - w (t + 1)) :=
  gradient_quadPot hH _ z

/-- `w̃_{t+1} - w̃_t = -(1-β) ∇φ_t(w̃_t)` (first equality of `eq:effective_update`). -/
theorem ema_increment_eq_neg_gradient [CompleteSpace E] (β : ℝ) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) - ema β w t = -(1 - β) • gradient (phi Id w t) (ema β w t) := by
  rw [gradient_phi isSymmetric_id, ema_succ_sub]
  rfl

/-- Algebraic identity behind the completed square:
`‖β b + (1-β) a‖² + β(1-β)‖a - b‖² = (1-β)‖a‖² + β‖b‖²`. -/
lemma norm_convex_comb_sq (β : ℝ) (a b : E) :
    ‖β • b + (1 - β) • a‖ ^ 2 + β * (1 - β) * ‖a - b‖ ^ 2
      = (1 - β) * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real,
    real_inner_comm a b]
  ring

/-- Completed square for the proximal objective (any `β ≠ 1`):
`φ_t(z) + β/(2(1-β)) ‖z - w̃_t‖² = ‖z - w̃_{t+1}‖²/(2(1-β)) + β φ_t(w̃_t)`. -/
theorem ema_proximal_eq {β : ℝ} (hβ1 : β ≠ 1) (w : ℕ → E) (t : ℕ) (z : E) :
    phi Id w t z + β / (2 * (1 - β)) * ‖z - ema β w t‖ ^ 2
      = ‖z - ema β w (t + 1)‖ ^ 2 / (2 * (1 - β)) + β * phi Id w t (ema β w t) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hz : z - ema β w (t + 1) = β • (z - ema β w t) + (1 - β) • (z - w (t + 1)) := by
    rw [ema_succ]; module
  have key := norm_convex_comb_sq β (z - w (t + 1)) (z - ema β w t)
  rw [← hz, show z - w (t + 1) - (z - ema β w t) = ema β w t - w (t + 1) by abel] at key
  simp only [phi, quadPot_id]
  field_simp
  linear_combination (-1 : ℝ) * key

/-- **`prop:moving_quadratic_potential`** (appendix A). For `β ∈ (0,1)` and `t ≥ 0`:
(1) `w̃_{t+1} - w̃_t = -(1-β) ∇φ_t(w̃_t)`;
(2) `-(1-β) ∇φ_t(w̃_t) = -(1-β) ∑_{s=0}^t α_s β^{t-s} u_s`;
(3) `w̃_{t+1}` is the unique minimizer of `z ↦ φ_t(z) + β/(2(1-β)) ‖z - w̃_t‖²`, i.e. the set
of global minimizers is exactly `{w̃_{t+1}}`. -/
theorem moving_quadratic_potential [CompleteSpace E] {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) (t + 1) - ema β (online w₀ α u) t
        = -(1 - β) • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t) ∧
    -(1 - β) • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t)
        = -(1 - β) • ∑ s ∈ range (t + 1), (α s * β ^ (t - s)) • u s ∧
    {z : E | ∀ y : E,
        phi Id (online w₀ α u) t z + β / (2 * (1 - β)) * ‖z - ema β (online w₀ α u) t‖ ^ 2
          ≤ phi Id (online w₀ α u) t y
            + β / (2 * (1 - β)) * ‖y - ema β (online w₀ α u) t‖ ^ 2}
      = {ema β (online w₀ α u) (t + 1)} := by
  refine ⟨ema_increment_eq_neg_gradient β _ t, ?_, ?_⟩
  · rw [← ema_increment_eq_neg_gradient, ema_succ_sub, ema_sub_online_succ]
  · have hpos : 0 < 2 * (1 - β) := by linarith
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ema_proximal_eq hβ1.ne]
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
      have : 0 ≤ ‖y - D‖ ^ 2 / (2 * (1 - β)) := div_nonneg (sq_nonneg _) hpos.le
      linarith

/-- Norm relation `‖w̃_{t+1} - w̃_t‖ = ((1-β)/β) ‖w̃_{t+1} - w_{t+1}‖` (`β ∈ (0,1]`). -/
theorem norm_ema_increment {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (w : ℕ → E) (t : ℕ) :
    ‖ema β w (t + 1) - ema β w t‖ = ((1 - β) / β) * ‖lag β w (t + 1)‖ := by
  rw [ema_increment hβ0.ne', norm_smul, norm_neg, Real.norm_of_nonneg]
  exact div_nonneg (by linarith) hβ0.le

/-- `eq:potential_shift`: `φ_t(z;H) - φ_{t-1}(z;H) = α_t u_tᵀ H (z - w_t) + (α_t²/2) u_tᵀ H u_t`
for symmetric `H`. -/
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

/-- Gradient recursion along the EMA trajectory:
`∇φ_{t+1}(w̃_{t+1}) = β ∇φ_t(w̃_t) + α_{t+1} u_{t+1}`. -/
theorem gradient_phi_ema_succ [CompleteSpace E] (β : ℝ) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E)
    (t : ℕ) :
    gradient (phi Id (online w₀ α u) (t + 1)) (ema β (online w₀ α u) (t + 1))
      = β • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t)
        + α (t + 1) • u (t + 1) := by
  simp only [gradient_phi isSymmetric_id, ContinuousLinearMap.id_apply]
  rw [online_succ _ _ _ (t + 1), ema_succ]
  module

/-- `eq:fixed_center_contraction`: `φ_t(w̃_{t+1}; H) = β² φ_t(w̃_t; H)` (any `H`, any `β`). -/
theorem fixed_center_contraction (β : ℝ) (H : E →L[ℝ] E) (w : ℕ → E) (t : ℕ) :
    phi H w t (ema β w (t + 1)) = β ^ 2 * phi H w t (ema β w t) := by
  unfold phi
  apply quadPot_of_sub_eq
  have := lag_succ β w t
  simpa [lag] using this

/-- `eq:potential_tracking`: for `β ≠ 0`,
`φ_t(w̃_t) = ‖w̃_{t+1} - w_{t+1}‖²/(2β²) = φ_t(w̃_{t+1})/β²`. -/
theorem potential_tracking {β : ℝ} (hβ : β ≠ 0) (w : ℕ → E) (t : ℕ) :
    phi Id w t (ema β w t) = ‖lag β w (t + 1)‖ ^ 2 / (2 * β ^ 2) ∧
    phi Id w t (ema β w t) = phi Id w t (ema β w (t + 1)) / β ^ 2 := by
  have hc := fixed_center_contraction β Id w t
  have hb : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  constructor
  · have : phi Id w t (ema β w (t + 1)) = (1 / 2) * ‖lag β w (t + 1)‖ ^ 2 := by
      simp [phi, quadPot_id, lag]
    rw [this] at hc
    field_simp
    linarith
  · rw [hc]; field_simp

end InnerProduct

end

end EMA
