/-
Worst-case tracking lag, domain bound, sharpness, equality characterization, memory restart,
and mean memory age for a general deterministic schedule `β : ℕ → ℝ`
(appendix B, `lem:worst_case` / `thm:worst_case`).
-/
import EMA.Tracking.Expansion

namespace EMA

open Finset

noncomputable section

/-- Partial weight sum: `∑_{t=0}^s q_{T,t} = β_{s:T}` for `s ≤ T`. -/
theorem weight_partial_sum (β : ℕ → ℝ) {T s : ℕ} (hs : s ≤ T) :
    ∑ t ∈ range (s + 1), weight β T t = retProd β s T := by
  induction s with
  | zero => simp [weight]
  | succ s ih =>
    have hret : retProd β s T = β s * retProd β (s + 1) T :=
      retProd_succ_left β (Nat.lt_of_succ_le hs)
    have hw : weight β T (s + 1) = (1 - β s) * retProd β (s + 1) T := by
      rw [weight_of_pos (β := β) (T := T) (t := s + 1) (by omega), show s + 1 - 1 = s by omega]
    calc
      ∑ t ∈ range (s + 1 + 1), weight β T t
          = retProd β s T + weight β T (s + 1) := by
            rw [sum_range_succ, ih (Nat.le_of_succ_le hs)]
      _ = retProd β (s + 1) T := by rw [hret, hw]; ring

/-- `∑_{t=0}^{T-1} q_{T,t} = β_{T-1}` for `T ≥ 1`. -/
theorem weight_sum_lt (β : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ range T, weight β T t = β (T - 1) := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  rw [weight_partial_sum β (by omega : S ≤ S + 1), retProd_step]
  simp

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma online_sub_online (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {t T : ℕ} (h : t ≤ T) :
    online w₀ α u t - online w₀ α u T = ∑ s ∈ Ico t T, α s • u s := by
  rw [online_eq, online_eq, ← sum_range_add_sum_Ico _ h]
  abel

lemma lag_eq_weighted_diff (β : ℕ → ℝ) (w : ℕ → E) (T : ℕ) :
    lag β w T = ∑ t ∈ range T, weight β T t • (w t - w T) := by
  have h1 : lag β w T = ∑ t ∈ range (T + 1), weight β T t • (w t - w T) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, weight_sum, one_smul, lag, ema_eq_weighted]
  rw [h1, sum_range_succ, sub_self, smul_zero, add_zero]

/-- Worst-case lag upper bound: `‖w̃_T - w_T‖ ≤ G ∑_{t<T} α_t β_{t:T}`. -/
theorem lag_norm_le {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k) {G : ℝ} (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) {u : ℕ → E} (T : ℕ) (hu : ∀ t < T, ‖u t‖ ≤ G) :
    ‖lag β (online w₀ α u) T‖ ≤ G * ∑ t ∈ range T, α t * retProd β t T := by
  rw [lag_online_eq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  have hc : 0 ≤ α t * retProd β t T := mul_nonneg (hα t) (retProd_nonneg hβ t T)
  rw [norm_smul, Real.norm_of_nonneg hc, mul_comm G]
  exact mul_le_mul_of_nonneg_left (hu t (mem_range.mp ht)) hc

/-- Exact attainment for constant-direction updates `u_t = G e`. -/
theorem lag_norm_eq_of_const {β : ℕ → ℝ} (hβ : ∀ t, 0 ≤ β t) {G : ℝ} (hG : 0 ≤ G) (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) {e : E} (he : ‖e‖ = 1) (T : ℕ) :
    ‖lag β (online w₀ α (fun _ => G • e)) T‖ = G * ∑ t ∈ range T, α t * retProd β t T := by
  rw [lag_online_eq]
  simp_rw [smul_smul, ← sum_smul]
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg]
  · rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  · exact sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hα t) (retProd_nonneg hβ t T)) hG

/-- Sharpness witness for `lem:worst_case`. -/
theorem lag_sharp [Nontrivial E] {β : ℕ → ℝ} (hβ : ∀ t, 0 ≤ β t)
    {G : ℝ} (hG : 0 ≤ G) (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (T : ℕ) :
    ∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
      ‖lag β (online w₀ α u) T‖ = G * ∑ t ∈ range T, α t * retProd β t T := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨fun _ => G • e, fun _ => ?_, lag_norm_eq_of_const hβ hG w₀ hα he T⟩
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hG]

/-- **`lem:worst_case`** (appendix B, general schedule `β_t ∈ (0, 1)`):
upper bound and sharpness. -/
theorem worst_case [Nontrivial E] {β : ℕ → ℝ} (hβ : ∀ t, 0 ≤ β t)
    {G : ℝ} (hG : 0 ≤ G) (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (T : ℕ) :
    (∀ u : ℕ → E, (∀ t < T, ‖u t‖ ≤ G) →
      ‖lag β (online w₀ α u) T‖ ≤ G * ∑ t ∈ range T, α t * retProd β t T) ∧
    (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧
      ‖lag β (online w₀ α u) T‖ = G * ∑ t ∈ range T, α t * retProd β t T) :=
  ⟨fun _ hu => lag_norm_le hβ w₀ hα T hu, lag_sharp hβ hG w₀ hα T⟩

/-- Bounded-domain refinement `eq:tracking_domain_bound` for general `β_t ∈ [0, 1]`. -/
theorem lag_domain_bound {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) {G D : ℝ}
    (w₀ : E) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T)
    (hu : ∀ t < T, ‖u t‖ ≤ G) (W : Set E) (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hw : ∀ t ≤ T, online w₀ α u t ∈ W) :
    ‖lag β (online w₀ α u) T‖
        ≤ ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s) ∧
    ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s)
        ≤ min (β (T - 1) * D) (G * ∑ t ∈ range T, α t * retProd β t T) := by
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
        _ = β (T - 1) * D := by rw [← sum_mul, weight_sum_lt β hT]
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
        _ = G * ∑ s ∈ range T, α s * retProd β s T := by
            congr 1; refine sum_congr rfl fun s hs => ?_
            rw [← sum_mul, weight_partial_sum β (mem_range.mp hs).le, mul_comm]

/-- Memory restart identity from `T₀`. -/
theorem memory_restart (β : ℕ → ℝ) (w : ℕ → E) (T₀ k : ℕ) :
    ema β w (T₀ + k)
      = retProd β T₀ (T₀ + k) • ema β w T₀
        + ∑ t ∈ Ico (T₀ + 1) (T₀ + k + 1), weight β (T₀ + k) t • w t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega, ema_succ, ih,
      smul_add, smul_smul, retProd_succ_right β (by omega : T₀ ≤ T₀ + k),
      mul_comm (β (T₀ + k)), sum_Ico_succ_top (by omega : T₀ + 1 ≤ T₀ + k + 1),
      weight_succ_self, smul_sum]
    have hsum : ∑ t ∈ Ico (T₀ + 1) (T₀ + k + 1), weight β (T₀ + k + 1) t • w t
        = ∑ t ∈ Ico (T₀ + 1) (T₀ + k + 1), β (T₀ + k) • (weight β (T₀ + k) t • w t) := by
      refine sum_congr rfl fun t ht => ?_
      rw [weight_succ_of_le β (Nat.le_of_lt_succ (mem_Ico.mp ht).2), mul_smul]
    rw [hsum]; abel

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equality characterization in inner-product spaces: equality holds iff all `u_t = G e`. -/
theorem lag_norm_eq_iff {β : ℕ → ℝ} (hβ : ∀ t, 0 < β t) {G : ℝ} (hG : 0 < G) (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t) (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T)
    (hu : ∀ t < T, ‖u t‖ ≤ G) :
    ‖lag β (online w₀ α u) T‖ = G * ∑ t ∈ range T, α t * retProd β t T ↔
      ∃ e : E, ‖e‖ = 1 ∧ ∀ t < T, u t = G • e := by
  set c : ℕ → ℝ := fun t => α t * retProd β t T with hc
  have hcpos : ∀ t, 0 < c t := fun t => mul_pos (hα t) (retProd_pos hβ t T)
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
    have : ∑ t ∈ range T, (α t * retProd β t T) • u t
        = ∑ t ∈ range T, (α t * retProd β t T) • (G • e) :=
      sum_congr rfl fun t ht => by rw [hue t (mem_range.mp ht)]
    rw [this, ← lag_online_eq β w₀ α (fun _ => G • e) T]
    exact lag_norm_eq_of_const (fun t => (hβ t).le) hG.le w₀ (fun t => (hα t).le) he T

end InnerProduct

/-- Mean memory age identity: `∑_{t=0}^T q_{T,t} (T - t) = ∑_{k=1}^T β_{T-k:T}`. -/
theorem memory_age (β : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), weight β T t * ((T - t : ℕ) : ℝ) = meanAge β T := by
  unfold meanAge
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    have hstep : ∑ t ∈ range (T + 1), weight β (T + 1) t * ((T + 1 - t : ℕ) : ℝ)
        = β T * (∑ t ∈ range (T + 1), weight β T t * ((T - t : ℕ) : ℝ)
          + ∑ t ∈ range (T + 1), weight β T t) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hle : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [weight_succ_of_le β hle, show T + 1 - t = (T - t) + 1 by omega, Nat.cast_add,
        Nat.cast_one]
      ring
    have hsplit : Icc 1 (T + 1) = insert 1 (Icc 2 (T + 1)) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : 1 ∉ Icc 2 (T + 1) := by simp
    rw [hstep, ih, weight_sum, mul_add, mul_one, mul_sum, hsplit, sum_insert hnot]
    have h1 : retProd β (T + 1 - 1) (T + 1) = β T := by
      rw [show T + 1 - 1 = T by omega, retProd_succ_right β le_rfl, retProd_self, one_mul]
    rw [h1, add_comm (∑ k ∈ Icc 1 T, β T * retProd β (T - k) T) (β T)]
    congr 1
    refine sum_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - 1, ?_, by have := (mem_Icc.mp hj).1; omega⟩) (fun k hk => ?_)
    · rcases mem_Icc.mp hk with ⟨h1k, hkT⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases mem_Icc.mp hj with ⟨h2j, hjT⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases mem_Icc.mp hk with ⟨h1k, hkT⟩
      rw [show T + 1 - (k + 1) = T - k by omega, retProd_succ_right β (by omega : T - k ≤ T),
        mul_comm]

/-- The paper's sharp real-valued path, with terminal point zero. -/
def clippedPath (D G : ℝ) (α : ℕ → ℝ) (T t : ℕ) : ℝ :=
  min D (G * ∑ s ∈ Ico t T, α s)

/-- B.1, sharpness of the first bound in (B.1): exact attainment in the interval [0,D], with the original step-size schedule. -/
theorem lag_domain_attainment {β α : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t)
    (hβ1 : ∀ t, β t ≤ 1) (hα : ∀ t, 0 ≤ α t) {G D : ℝ}
    (hG : 0 ≤ G) (hD : 0 ≤ D) (T : ℕ) :
    ∃ w₀ : ℝ, ∃ u : ℕ → ℝ,
      (∀ t < T, ‖u t‖ ≤ G) ∧
      (∀ t ≤ T, online w₀ α u t ∈ Set.Icc (0 : ℝ) D) ∧
      ‖lag β (online w₀ α u) T‖ =
        ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s) := by
  let w := clippedPath D G α T
  have hw0 : ∀ t, 0 ≤ w t := fun t => le_min hD (mul_nonneg hG (sum_nonneg fun s _ => hα s))
  have hwD : ∀ t, w t ≤ D := fun t => min_le_left _ _
  have hwT : w T = 0 := by simp [w, clippedPath, min_eq_right hD]
  have hstep : ∀ t < T, 0 ≤ w t - w (t + 1) ∧ w t - w (t + 1) ≤ G * α t := by
    intro t ht
    have hs : Ico t T = insert t (Ico (t + 1) T) := by
      ext s; simp only [mem_Ico, mem_insert]; omega
    have hn : t ∉ Ico (t + 1) T := by simp
    have he : w t = min D (G * α t + G * ∑ s ∈ Ico (t + 1) T, α s) := by
      dsimp [w, clippedPath]
      rw [hs, sum_insert hn, mul_add]
    let a := G * α t
    let b := G * ∑ s ∈ Ico (t + 1) T, α s
    have ha : 0 ≤ a := mul_nonneg hG (hα t)
    change 0 ≤ w t - min D b ∧ w t - min D b ≤ a
    rw [he]
    change 0 ≤ min D (a + b) - min D b ∧ min D (a + b) - min D b ≤ a
    constructor
    · exact sub_nonneg.mpr (min_le_min le_rfl (by linarith))
    · by_cases h : D ≤ b
      · rw [min_eq_left h, min_eq_left (by linarith : D ≤ a + b)]; linarith
      · rw [min_eq_right (le_of_not_ge h)]
        linarith [min_le_right D (a + b)]
  let u : ℕ → ℝ := fun t => (w t - w (t + 1)) / α t
  have hu : ∀ t < T, ‖u t‖ ≤ G := by
    intro t ht
    have hs := hstep t ht
    by_cases h : α t = 0
    · simp [u, h, hG]
    · have hp : 0 < α t := lt_of_le_of_ne (hα t) (Ne.symm h)
      rw [Real.norm_eq_abs, show u t = (w t - w (t + 1)) / α t by rfl,
        abs_of_nonneg (div_nonneg hs.1 hp.le), div_le_iff₀ hp]
      exact hs.2
  have hwu : ∀ t < T, w t - α t * u t = w (t + 1) := by
    intro t ht
    by_cases h : α t = 0
    · have hs := hstep t ht
      rw [h, mul_zero] at hs
      simp only [h, zero_mul, sub_zero]
      linarith
    · dsimp [u]
      field_simp [h] <;> ring
  have hon : ∀ t ≤ T, online (w 0) α u t = w t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [online_succ, ih (by omega)]
      simpa [smul_eq_mul] using hwu t (by omega)
  refine ⟨w 0, u, hu, fun t ht => ?_, ?_⟩
  · rw [hon t ht]; exact ⟨hw0 t, hwD t⟩
  · rw [lag_eq_weighted_diff, hon T le_rfl, hwT]
    have hsum : (∑ t ∈ range T, weight β T t • (online (w 0) α u t - 0))
        = ∑ t ∈ range T, weight β T t * w t := by
      refine sum_congr rfl fun t ht => ?_
      rw [hon t (mem_range.mp ht).le, sub_zero, smul_eq_mul]
    rw [hsum, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun t _ =>
      mul_nonneg (weight_nonneg hβ0 hβ1 T t) (hw0 t))] <;> rfl

end

end EMA
