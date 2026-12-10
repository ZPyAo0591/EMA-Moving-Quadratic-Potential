/-
Deterministic tracking bounds (appendix B, `thm:worst_case`) and claims from its proof.

* `weight_partial_sum`  : `∑_{t=0}^{s} q_{T,t} = β^{T-s}` for `s ≤ T`.
* `weight_sum_lt`       : `∑_{t=0}^{T-1} q_{T,t} = β` for `T ≥ 1`.
* `lag_norm_le`         : `‖w̃_T - w_T‖ ≤ G ∑_{t<T} α_t β^{T-t}` (`eq:worst_case`).
* `lag_norm_eq_of_const`: equality for constant aligned updates `u_t = G e`, `‖e‖ = 1`.
* `lag_domain_bound`    : `eq:tracking_domain_bound` (both inequalities).
* `worst_case`          : **`thm:worst_case`**.
* `lag_norm_eq_iff`     : the equality characterisation in the proof (inner-product space).
* `memory_restart`, `memory_age`, `memory_size`, `lag_const_closed_form`: further proof claims.
-/
import EMA.Tracking.Expansion

namespace EMA

open Finset

noncomputable section

/-- `∑_{t=0}^{s} q_{T,t} = β^{T-s}` for `s ≤ T`. -/
theorem weight_partial_sum (β : ℝ) {T s : ℕ} (hs : s ≤ T) :
    ∑ t ∈ range (s + 1), weight β T t = β ^ (T - s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih (by omega), weight_of_pos (by omega : s + 1 ≠ 0),
      show T - s = (T - (s + 1)) + 1 by omega, pow_succ]
    ring

/-- `∑_{t=0}^{T-1} q_{T,t} = β` for `T ≥ 1`. -/
theorem weight_sum_lt (β : ℝ) {T : ℕ} (hT : 1 ≤ T) : ∑ t ∈ range T, weight β T t = β := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  rw [weight_partial_sum β (by omega : S ≤ S + 1), show S + 1 - S = 1 by omega, pow_one]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `w_t - w_T = ∑_{s=t}^{T-1} α_s u_s` for `t ≤ T`. -/
lemma online_sub_online (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {t T : ℕ} (h : t ≤ T) :
    online w₀ α u t - online w₀ α u T = ∑ s ∈ Ico t T, α s • u s := by
  rw [online_eq, online_eq, ← sum_range_add_sum_Ico _ h]
  abel

/-- `w̃_T - w_T = ∑_{t=0}^{T-1} q_{T,t} (w_t - w_T)`. -/
lemma lag_eq_weighted_diff (β : ℝ) (w : ℕ → E) (T : ℕ) :
    lag β w T = ∑ t ∈ range T, weight β T t • (w t - w T) := by
  have h1 : lag β w T = ∑ t ∈ range (T + 1), weight β T t • (w t - w T) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, weight_sum, one_smul, lag,
      ema_eq_weighted]
  rw [h1, sum_range_succ, sub_self, smul_zero, add_zero]

/-- `eq:worst_case`: under `‖u_t‖ ≤ G` (`t < T`), `α_t ≥ 0`, `β ≥ 0`:
`‖w̃_T - w_T‖ ≤ G ∑_{t=0}^{T-1} α_t β^{T-t}`. -/
theorem lag_norm_le {β : ℝ} (hβ : 0 ≤ β) {G : ℝ} (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t)
    (u : ℕ → E) (T : ℕ) (hu : ∀ t < T, ‖u t‖ ≤ G) :
    ‖lag β (online w₀ α u) T‖ ≤ G * ∑ t ∈ range T, α t * β ^ (T - t) := by
  rw [lag_online_eq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  have hc : 0 ≤ α t * β ^ (T - t) := mul_nonneg (hα t) (pow_nonneg hβ _)
  rw [norm_smul, Real.norm_of_nonneg hc, mul_comm G]
  exact mul_le_mul_of_nonneg_left (hu t (mem_range.mp ht)) hc

/-- Sharpness of `eq:worst_case`: constant aligned updates `u_t = G e` with `‖e‖ = 1`
attain the bound. -/
theorem lag_norm_eq_of_const {β : ℝ} (hβ : 0 ≤ β) {G : ℝ} (hG : 0 ≤ G) (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) {e : E} (he : ‖e‖ = 1) (T : ℕ) :
    ‖lag β (online w₀ α (fun _ => G • e)) T‖ = G * ∑ t ∈ range T, α t * β ^ (T - t) := by
  rw [lag_online_eq]
  simp_rw [smul_smul, ← sum_smul]
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg]
  · rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  · exact sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hα t) (pow_nonneg hβ _)) hG

/-- `eq:tracking_domain_bound`. Let `β ∈ [0,1]`, `α_t ≥ 0`, `‖u_t‖ ≤ G` (`t < T`), `T ≥ 1`, and
let `W` be a set of diameter at most `D` containing `w_0, …, w_T`. Then
`‖w̃_T - w_T‖ ≤ ∑_{t=0}^{T-1} q_{T,t} min{D, G ∑_{s=t}^{T-1} α_s}
  ≤ min{β D, G ∑_{t=0}^{T-1} α_t β^{T-t}}`. -/
theorem lag_domain_bound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {G D : ℝ} (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T)
    (hu : ∀ t < T, ‖u t‖ ≤ G) (W : Set E) (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hw : ∀ t ≤ T, online w₀ α u t ∈ W) :
    ‖lag β (online w₀ α u) T‖
        ≤ ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s) ∧
    ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s)
        ≤ min (β * D) (G * ∑ t ∈ range T, α t * β ^ (T - t)) := by
  have hq : ∀ t, 0 ≤ weight β T t := weight_nonneg hβ0 hβ1 T
  constructor
  · rw [lag_eq_weighted_diff]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    have htT : t ≤ T := (mem_range.mp ht).le
    rw [norm_smul, Real.norm_of_nonneg (hq t)]
    refine mul_le_mul_of_nonneg_left (le_min (hW _ (hw t htT) _ (hw T le_rfl)) ?_) (hq t)
    rw [online_sub_online w₀ α u htT, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hα s), mul_comm G]
    exact mul_le_mul_of_nonneg_left (hu s (mem_Ico.mp hs).2) (hα s)
  · refine le_min ?_ ?_
    · calc ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s)
          ≤ ∑ t ∈ range T, weight β T t * D :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hq t)
        _ = β * D := by rw [← sum_mul, weight_sum_lt β hT]
    · calc ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s)
          ≤ ∑ t ∈ range T, weight β T t * (G * ∑ s ∈ Ico t T, α s) :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hq t)
        _ = G * ∑ t ∈ range T, ∑ s ∈ Ico t T, weight β T t * α s := by
            rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
            rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun s _ => by ring
        _ = G * ∑ s ∈ range T, ∑ t ∈ range (s + 1), weight β T t * α s := by
            congr 1
            refine sum_comm' fun t s => ?_
            simp only [mem_range, mem_Ico]
            omega
        _ = G * ∑ s ∈ range T, α s * β ^ (T - s) := by
            congr 1; refine sum_congr rfl fun s hs => ?_
            rw [← sum_mul, weight_partial_sum β (mem_range.mp hs).le, mul_comm]

/-- **`thm:worst_case`** (appendix B). Let `β ∈ (0,1)`, `α_t > 0`, `‖u_t‖ ≤ G` for all `t`
(`ass:bounded_updates`) and `T ≥ 1`.
(1) `‖w̃_T - w_T‖ ≤ G ∑_{t=0}^{T-1} α_t β^{T-t}`;
(2) the bound is sharp without a diameter constraint: in any nontrivial space there are
admissible updates (`‖u'_t‖ ≤ G` for all `t`) attaining it;
(3) if moreover the iterates lie in a set `W` of diameter at most `D`
(`ass:bounded_domain`), then `eq:tracking_domain_bound` holds. -/
theorem worst_case [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {G : ℝ} (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t) (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) {T : ℕ} (hT : 1 ≤ T) :
    ‖lag β (online w₀ α u) T‖ ≤ G * ∑ t ∈ range T, α t * β ^ (T - t) ∧
    (∃ u' : ℕ → E, (∀ t, ‖u' t‖ ≤ G) ∧
      ‖lag β (online w₀ α u') T‖ = G * ∑ t ∈ range T, α t * β ^ (T - t)) ∧
    ∀ (W : Set E) (D : ℝ), (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D) →
      (∀ t, online w₀ α u t ∈ W) →
      ‖lag β (online w₀ α u) T‖
          ≤ ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s) ∧
      ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s)
          ≤ min (β * D) (G * ∑ t ∈ range T, α t * β ^ (T - t)) := by
  have hα' : ∀ t, 0 ≤ α t := fun t => (hα t).le
  have hG : 0 ≤ G := (norm_nonneg _).trans (hu 0)
  refine ⟨lag_norm_le hβ0.le w₀ hα' u T (fun t _ => hu t), ?_, fun W D hW hw =>
    lag_domain_bound hβ0.le hβ1.le w₀ hα' u hT (fun t _ => hu t) W hW (fun t _ => hw t)⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨fun _ => G • e, fun t => ?_, lag_norm_eq_of_const hβ0.le hG w₀ hα' he T⟩
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hG]

/-- `eq:memory_restart`: `w̃_T = β^{T-T₀} w̃_{T₀} + (1-β) ∑_{t=T₀+1}^{T} β^{T-t} w_t`. -/
theorem memory_restart (β : ℝ) (w : ℕ → E) (T₀ k : ℕ) :
    ema β w (T₀ + k) = β ^ k • ema β w T₀
      + (1 - β) • ∑ t ∈ Ico (T₀ + 1) (T₀ + k + 1), β ^ (T₀ + k - t) • w t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hS : ∑ t ∈ Ico (T₀ + 1) (T₀ + k + 1), β ^ (T₀ + k + 1 - t) • w t
        = β • ∑ t ∈ Ico (T₀ + 1) (T₀ + k + 1), β ^ (T₀ + k - t) • w t := by
      rw [smul_sum]
      refine sum_congr rfl fun t ht => ?_
      have := (mem_Ico.mp ht).2
      rw [show T₀ + k + 1 - t = (T₀ + k - t) + 1 by omega, pow_succ, smul_smul, mul_comm]
    rw [show T₀ + (k + 1) = T₀ + k + 1 by ring, ema_succ, ih,
      sum_Ico_succ_top (by omega : T₀ + 1 ≤ T₀ + k + 1), hS,
      show T₀ + k + 1 - (T₀ + k + 1) = 0 by omega, pow_zero, one_smul, pow_succ]
    module

/-- Constant learning rate closed form: `G ∑_{t<T} α β^{T-t} = α G β (1-β^T)/(1-β)`. -/
theorem lag_const_closed_form {β : ℝ} (hβ1 : β ≠ 1) (α G : ℝ) (T : ℕ) :
    G * ∑ t ∈ range T, α * β ^ (T - t) = α * G * β * (1 - β ^ T) / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hs : ∑ t ∈ range T, β ^ (T - t) = β * (1 - β ^ T) / (1 - β) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, show T + 1 - T = 1 by omega, pow_one]
      have : ∑ t ∈ range T, β ^ (T + 1 - t) = β * ∑ t ∈ range T, β ^ (T - t) := by
        rw [mul_sum]; refine sum_congr rfl fun t ht => ?_
        rw [show T + 1 - t = (T - t) + 1 by have := mem_range.mp ht; omega, pow_succ, mul_comm]
      rw [this, ih]; field_simp; ring
  rw [← mul_sum, hs]; field_simp

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equality case of `eq:worst_case`: for `β > 0`, `α_t > 0`, `G > 0`, `T ≥ 1` and
`‖u_t‖ ≤ G` (`t < T`), equality holds iff `u_t = G e` for all `t < T` and a common unit
vector `e`. -/
theorem lag_norm_eq_iff {β : ℝ} (hβ : 0 < β) {G : ℝ} (hG : 0 < G) (w₀ : E) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) (hu : ∀ t < T, ‖u t‖ ≤ G) :
    ‖lag β (online w₀ α u) T‖ = G * ∑ t ∈ range T, α t * β ^ (T - t) ↔
      ∃ e : E, ‖e‖ = 1 ∧ ∀ t < T, u t = G • e := by
  set c : ℕ → ℝ := fun t => α t * β ^ (T - t) with hc
  have hcpos : ∀ t, 0 < c t := fun t => mul_pos (hα t) (pow_pos hβ _)
  constructor
  · intro heq
    set L := lag β (online w₀ α u) T
    have hsum_pos : 0 < ∑ t ∈ range T, c t :=
      sum_pos (fun t _ => hcpos t) ⟨0, mem_range.mpr (by omega)⟩
    have hLpos : 0 < ‖L‖ := by rw [heq]; exact mul_pos hG hsum_pos
    set e := ‖L‖⁻¹ • L
    have he : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hLpos.ne']
    refine ⟨e, he, ?_⟩
    -- ⟪e, L⟫ = ‖L‖ and L = ∑ c_t u_t
    have heL : inner ℝ e L = ‖L‖ := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      field_simp
    have hLsum : L = ∑ t ∈ range T, c t • u t := lag_online_eq β w₀ α u T
    have key : ∑ t ∈ range T, c t * (G - inner ℝ e (u t)) = 0 := by
      have : inner ℝ e L = ∑ t ∈ range T, c t * inner ℝ e (u t) := by
        rw [hLsum, inner_sum]; exact sum_congr rfl fun t _ => inner_smul_right _ _ _
      simp only [mul_sub, sum_sub_distrib]
      rw [← this, heL, heq, mul_sum]
      simp only [hc]; rw [sub_eq_zero]; exact sum_congr rfl fun t _ => by ring
    have hterm : ∀ t < T, ‖u t - G • e‖ ^ 2 ≤ 2 * G * (G - inner ℝ e (u t)) := by
      intro t ht
      have h1 : ‖u t - G • e‖ ^ 2 = ‖u t‖ ^ 2 - 2 * G * inner ℝ e (u t) + G ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, Real.norm_of_nonneg hG.le,
          real_inner_comm]
        ring
      have h2 : ‖u t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu t ht) 2
      rw [h1]; nlinarith
    have hnn : ∀ t ∈ range T, 0 ≤ c t * (G - inner ℝ e (u t)) := by
      intro t ht
      have := hterm t (mem_range.mp ht)
      have : 0 ≤ G - inner ℝ e (u t) := by
        by_contra hneg
        have : 2 * G * (G - inner ℝ e (u t)) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (lt_of_not_ge hneg)
        linarith [sq_nonneg ‖u t - G • e‖]
      exact mul_nonneg (hcpos t).le this
    intro t ht
    have hzero := (sum_eq_zero_iff_of_nonneg hnn).mp key t (mem_range.mpr ht)
    have hg : G - inner ℝ e (u t) = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (hcpos t).ne'
      · exact h
    have := hterm t ht
    rw [hg, mul_zero] at this
    have : ‖u t - G • e‖ = 0 := by nlinarith [norm_nonneg (u t - G • e)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · rintro ⟨e, he, hue⟩
    rw [lag_online_eq]
    have : ∑ t ∈ range T, (α t * β ^ (T - t)) • u t
        = ∑ t ∈ range T, (α t * β ^ (T - t)) • (G • e) :=
      sum_congr rfl fun t ht => by rw [hue t (mem_range.mp ht)]
    rw [this, ← lag_online_eq β w₀ α (fun _ => G • e) T]
    exact lag_norm_eq_of_const hβ.le hG.le w₀ (fun t => (hα t).le) he T

end InnerProduct

/-- `eq:memory_age`: `∑_{t=0}^T q_{T,t}(T-t) = β(1-β^T)/(1-β)` (`β ≠ 1`). -/
theorem memory_age {β : ℝ} (hβ1 : β ≠ 1) (T : ℕ) :
    ∑ t ∈ range (T + 1), weight β T t * ((T : ℝ) - t) = β * (1 - β ^ T) / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ (n := T + 1)]
    have : ∑ t ∈ range (T + 1), weight β (T + 1) t * (((T + 1 : ℕ) : ℝ) - t)
        = β * ∑ t ∈ range (T + 1), weight β T t * ((T : ℝ) - t)
          + β * ∑ t ∈ range (T + 1), weight β T t := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))]
      push_cast; ring
    rw [this, ih, weight_sum]
    push_cast
    field_simp
    ring

/-- `eq:memory_size`: `(∑_{t=0}^T q_{T,t}²)⁻¹ = (1+β)/(1-β+2β^{2T+1})` for `β ∈ (0,1)`. -/
theorem memory_size {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (T : ℕ) :
    (∑ t ∈ range (T + 1), weight β T t ^ 2)⁻¹ = (1 + β) / (1 - β + 2 * β ^ (2 * T + 1)) := by
  have hsq : ∑ t ∈ range (T + 1), weight β T t ^ 2
      = (1 - β + 2 * β ^ (2 * T + 1)) / (1 + β) := by
    induction T with
    | zero => simp; field_simp; ring
    | succ T ih =>
      rw [sum_range_succ (n := T + 1), weight_succ_self]
      have : ∑ t ∈ range (T + 1), weight β (T + 1) t ^ 2
          = β ^ 2 * ∑ t ∈ range (T + 1), weight β T t ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun t ht => ?_
        rw [weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))]; ring
      rw [this, ih]
      have : (1 + β) ≠ 0 := by linarith
      field_simp
      ring
  rw [hsq, inv_div]

end

end EMA
