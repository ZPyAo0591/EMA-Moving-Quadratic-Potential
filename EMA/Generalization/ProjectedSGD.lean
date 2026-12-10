/-
Projected minibatch SGD (the minibatch specialization of `thm:independent_exposure_bound` and the
algorithm of `thm:explicit_signed_gap`), pathwise.

Setting: a closed convex nonempty region `W` of a real Hilbert space `E` (paper `ℝ^d`), the metric
projection `Π_W` (`metricProj`), per-sample gradients `grad w z` (the paper's `∇ℓ(w; z)`), batch
size `b ≥ 1`, learning rate `α ≥ 0`, a data-independent schedule `J : ℕ → Fin b → Fin N`
(`J t l` = index drawn on draw `l` of batch `t`), and a dataset `S : Fin N → 𝒵`.

* `batchGrad` : `g_ℬ(w) = b⁻¹ ∑_{z ∈ ℬ} ∇ℓ(w; z)`; `psgd` : `w_{t+1} = Π_W(w_t - α g_{ℬ_t}(w_t))`.
* `batch_contraction` : `‖w - v - α(g_ℬ(w) - g_ℬ(v))‖ ≤ (1 - 2αλ + α²L²)^{1/2} ‖w - v‖` on `W`.
* `psgd_pair_recursion` : `eq:minibatch_pair_recursion`,
  `‖d_{t+1,i}‖ ≤ r‖d_{t,i}‖ + (2αG/b) ∑_l I_{t,l,i}` for `S` and `S_i = update S i z`.
* `psgd_exposure` : `‖w̃_T - w̃_{T,i}‖ ≤ ∑_t q_{T,t}‖d_{t,i}‖ ≤ x_i = (2αG/b) ∑_{s<T} h_{T-1-s} ∑_l I_{s,l,i}`.
* `sum_exposure` : `∑_i x_i = 2αG ∑_{k<T} h_k` (each draw selects exactly one index).
-/
import EMA.Auxiliary.MetricProjection
import EMA.Generalization.SamplePropagation
import EMA.Generalization.ResponseMass

namespace EMA

open MeasureTheory Finset
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {𝒵 : Type*} {N b : ℕ}

/-- Minibatch gradient `g_ℬ(w) = b⁻¹ ∑_l ∇ℓ(w; Z_{J_l})`. -/
def batchGrad (grad : E → 𝒵 → E) (S : Fin N → 𝒵) (J : Fin b → Fin N) (w : E) : E :=
  (b : ℝ)⁻¹ • ∑ l, grad w (S (J l))

/-- Projected minibatch SGD `w_0 = w₀`, `w_{t+1} = Π_W(w_t - α g_{ℬ_t}(w_t))`. -/
def psgd (W : Set E) (grad : E → 𝒵 → E) (α : ℝ) (w₀ : E) (J : ℕ → Fin b → Fin N)
    (S : Fin N → 𝒵) : ℕ → E
  | 0 => w₀
  | t + 1 => metricProj W (psgd W grad α w₀ J S t
      - α • batchGrad grad S (J t) (psgd W grad α w₀ J S t))

/-- Number of draws of a batch that select index `i`: `∑_l I_{t,l,i}`. -/
def drawCount (J : Fin b → Fin N) (i : Fin N) : ℝ := ∑ l, if J l = i then 1 else 0

lemma drawCount_nonneg (J : Fin b → Fin N) (i : Fin N) : 0 ≤ drawCount J i :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma drawCount_le (J : Fin b → Fin N) (i : Fin N) : drawCount J i ≤ b := by
  calc drawCount J i ≤ ∑ _l : Fin b, (1 : ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = b := by simp

/-- Every draw selects exactly one index: `∑_i ∑_l I_{t,l,i} = b`. -/
lemma sum_drawCount (J : Fin b → Fin N) : ∑ i, drawCount J i = b := by
  simp only [drawCount]
  rw [sum_comm]
  simp

variable [CompleteSpace E] {W : Set E}

lemma psgd_mem (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) {grad : E → 𝒵 → E}
    {α : ℝ} {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S : Fin N → 𝒵) :
    ∀ t, psgd W grad α w₀ J S t ∈ W
  | 0 => hw₀
  | _ + 1 => metricProj_mem hne hcl hcv _

/-- One-step contraction under `λ`-strong monotonicity and `L`-Lipschitz per-sample gradients
(both preserved by averaging). -/
lemma batch_contraction {grad : E → 𝒵 → E} {L lam α : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    (hLip : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (S : Fin N → 𝒵) (J : Fin b → Fin N) {w v : E} (hw : w ∈ W) (hv : v ∈ W) :
    ‖(w - v) - α • (batchGrad grad S J w - batchGrad grad S J v)‖
      ≤ √(1 - 2 * α * lam + α ^ 2 * L ^ 2) * ‖w - v‖ := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  set Δ := batchGrad grad S J w - batchGrad grad S J v with hΔ
  have hΔeq : Δ = (b : ℝ)⁻¹ • ∑ l, (grad w (S (J l)) - grad v (S (J l))) := by
    rw [hΔ, batchGrad, batchGrad, ← smul_sub, sum_sub_distrib]
  have hin : lam * ‖w - v‖ ^ 2 ≤ ⟪Δ, w - v⟫ := by
    rw [hΔeq, real_inner_smul_left, sum_inner]
    have h := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin b))) => hmono (S (J l)) w hw v hv
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [le_inv_mul_iff₀ hbr]
    linarith
  have hno : ‖Δ‖ ≤ L * ‖w - v‖ := by
    rw [hΔeq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hbr]
    have h := (norm_sum_le univ fun l => grad w (S (J l)) - grad v (S (J l))).trans
      (sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin b))) => hLip (S (J l)) w hw v hv)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [inv_mul_le_iff₀ hbr]
    linarith
  have hsq : ‖(w - v) - α • Δ‖ ^ 2 ≤ (1 - 2 * α * lam + α ^ 2 * L ^ 2) * ‖w - v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, real_inner_smul_right,
      real_inner_comm]
    have h2 : ‖Δ‖ ^ 2 ≤ L ^ 2 * ‖w - v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hno 2
    nlinarith [mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ 2 * α),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg α)]
  calc ‖(w - v) - α • Δ‖ = √(‖(w - v) - α • Δ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((1 - 2 * α * lam + α ^ 2 * L ^ 2) * ‖w - v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Replacing `Z_i` changes the minibatch gradient only through the draws selecting `i`. -/
lemma batchGrad_replace {grad : E → 𝒵 → E} {G : ℝ} (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (S : Fin N → 𝒵) (i : Fin N) (z : 𝒵) (J : Fin b → Fin N) {w : E} (hw : w ∈ W) :
    ‖batchGrad grad S J w - batchGrad grad (Function.update S i z) J w‖
      ≤ 2 * G / b * drawCount J i := by
  rw [batchGrad, batchGrad, ← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_inv, Nat.abs_cast]
  have h : ‖∑ l, (grad w (S (J l)) - grad w (Function.update S i z (J l)))‖
      ≤ 2 * G * drawCount J i := by
    rw [drawCount, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    by_cases hl : J l = i
    · rw [if_pos hl, mul_one]
      refine (norm_sub_le _ _).trans ?_
      linarith [hG (S (J l)) w hw, hG (Function.update S i z (J l)) w hw]
    · rw [if_neg hl, mul_zero, Function.update_of_ne hl, sub_self, norm_zero]
  calc (b : ℝ)⁻¹ * ‖∑ l, (grad w (S (J l)) - grad w (Function.update S i z (J l)))‖
      ≤ (b : ℝ)⁻¹ * (2 * G * drawCount J i) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- `eq:minibatch_pair_recursion`. -/
theorem psgd_pair_recursion (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G L lam α : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLip : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S : Fin N → 𝒵) (i : Fin N) (z : 𝒵)
    (t : ℕ) :
    ‖psgd W grad α w₀ J S (t + 1) - psgd W grad α w₀ J (Function.update S i z) (t + 1)‖
      ≤ √(1 - 2 * α * lam + α ^ 2 * L ^ 2)
          * ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i z) t‖
        + 2 * α * G / b * drawCount (J t) i := by
  set w := psgd W grad α w₀ J S t
  set v := psgd W grad α w₀ J (Function.update S i z) t
  have hw : w ∈ W := psgd_mem hne hcl hcv hw₀ J S t
  have hv : v ∈ W := psgd_mem hne hcl hcv hw₀ J _ t
  simp only [psgd]
  refine (norm_metricProj_sub_le hne hcl hcv _ _).trans ?_
  have e : (w - α • batchGrad grad S (J t) w) - (v - α • batchGrad grad (Function.update S i z) (J t) v)
      = ((w - v) - α • (batchGrad grad S (J t) w - batchGrad grad S (J t) v))
        + α • (batchGrad grad (Function.update S i z) (J t) v - batchGrad grad S (J t) v) := by
    simp only [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (batch_contraction hb hα hLip hmono S (J t) hw hv) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, norm_sub_rev,
    show 2 * α * G / b * drawCount (J t) i = α * (2 * G / b * drawCount (J t) i) by ring]
  exact mul_le_mul_of_nonneg_left (batchGrad_replace hG S i z (J t) hv) hα

/-- Retained exposure: `‖w̃_T - w̃_{T,i}‖ ≤ (2αG/b) ∑_{s<T} h_{T-1-s} ∑_l I_{s,l,i}`, with
`h_k = responseKernel β r k`, `r = (1 - 2αλ + α²L²)^{1/2}`. -/
theorem psgd_exposure (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G L lam α β : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLip : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S : Fin N → 𝒵) (i : Fin N) (z : 𝒵)
    (T : ℕ) :
    ‖ema β (psgd W grad α w₀ J S) T - ema β (psgd W grad α w₀ J (Function.update S i z)) T‖
      ≤ ∑ t ∈ range (T + 1), weight β T t
          * ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i z) t‖ ∧
    ∑ t ∈ range (T + 1), weight β T t
          * ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i z) t‖
      ≤ 2 * α * G / b * ∑ s ∈ range T,
          responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) (T - 1 - s) * drawCount (J s) i := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  set d : ℕ → ℝ := fun t =>
    ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i z) t‖ with hd
  have hG0 : 0 ≤ G := by
    obtain ⟨w, hw⟩ := hne
    exact (norm_nonneg _).trans (hG z w hw)
  constructor
  · rw [← ema_sub, ema_eq_weighted]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hβ0.le hβ1.le T t)]
  · have hk : ∀ s, 0 ≤ 2 * α * G / b * drawCount (J s) i := fun s =>
      mul_nonneg (by positivity) (drawCount_nonneg _ _)
    have hrec : ∀ t, d (t + 1) ≤ r * d t + 2 * α * G / b * drawCount (J t) i := fun t =>
      psgd_pair_recursion hne hcl hcv hb hα hG hLip hmono hw₀ J S i z t
    have h := retained_scalar_response hβ0 hβ1 d (fun s => 2 * α * G / b * drawCount (J s) i)
      (fun _ => r) (fun t => norm_nonneg _) hk (fun _ => Real.sqrt_nonneg _)
      (by simp [hd, psgd]) hrec T
    refine h.trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hsT := mem_range.mp hs
    have e : ∑ t ∈ Ioc s T, weight β T t * ∏ _j ∈ Ioo s t, r
        = ∑ t ∈ Ioc s T, weight β T t * r ^ (t - 1 - s) := by
      refine sum_congr rfl fun t _ => ?_
      rw [prod_const, Nat.card_Ioo, Nat.sub_right_comm]
    rw [e, responseKernel_eq_Ioc β r hsT]
    ring

/-- `∑_i x_i = 2αG ∑_{k<T} h_k`. -/
lemma sum_exposure (J : ℕ → Fin b → Fin N) (hb : 0 < b) (c : ℕ → ℝ) (T : ℕ) (α G : ℝ) :
    ∑ i, 2 * α * G / b * ∑ s ∈ range T, c (T - 1 - s) * drawCount (J s) i
      = 2 * α * G * ∑ k ∈ range T, c k := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, sum_drawCount]
  rw [← sum_range_reflect c T, ← sum_mul]
  field_simp

end

end EMA
