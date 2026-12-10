/-
Asymptotic and sharpness remarks in the proof of `thm:worst_case` (appendix B).

* `half_life`              : the retained weight `β^k` first drops to `1/2` at
                             `k = ⌈log(1/2)/log β⌉`.
* `eventually_le_of_contraction` : tail bound for `a_{t+1} ≤ c(a_t + b_t)` (restart argument).
* `lag_limsup_le`          : `limsup ‖w̃_t - w_t‖ ≤ β/(1-β) · limsup ‖α_t u_t‖` (in `[0,∞]`).
* `update_limsup_le`       : `eq:tracking_limsup`,
                             `limsup ‖α_t u_t‖ ≤ (1+β)/β · limsup ‖w̃_t - w_t‖` (in `[0,∞]`).
* `lag_limsup_const`, `update_limsup_alternating` : constant and alternating step increments
                             attain the two constants (with equality of the limsups).
* `lag_tendsto_zero_iff`   : `w̃_t - w_t → 0 ⇔ α_t u_t → 0`.
* `domain_bound_sharp`     : the example `w_t = min{D, G∑_{s=t}^{T-1} α_s} e` on `W = [0,D]e`
                             attains the first bound of `eq:tracking_domain_bound`.

The limsups are taken in `ℝ≥0∞` of the extended norms `‖·‖ₑ`, so they always exist and
may be `∞`, as in the paper (no boundedness assumption on the updates).
-/
import EMA.Tracking.WorstCase

namespace EMA

open Finset Filter Topology

noncomputable section

/-! ### Half-life of the retained weight -/

/-- The retained weight of states at least `k` steps old is `∑_{t≤T-k} q_{T,t} = β^k`
(`weight_partial_sum`). For `0<β<1`, its half-life `⌈log(1/2)/log β⌉` is the least `k` with
`β^k ≤ 1/2`. -/
theorem half_life {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsLeast {k : ℕ | β ^ k ≤ 1 / 2} ⌈Real.log (1 / 2) / Real.log β⌉₊ := by
  have hlog : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have key : ∀ k : ℕ, β ^ k ≤ 1 / 2 ↔ ⌈Real.log (1 / 2) / Real.log β⌉₊ ≤ k := by
    intro k
    rw [Nat.ceil_le, div_le_iff_of_neg hlog, ← Real.log_pow,
      Real.log_le_log_iff (pow_pos hβ0 k) (by norm_num)]
  refine ⟨(key _).mpr le_rfl, fun k hk => (key k).mp hk⟩

/-- Retained weight of the states at least `k` steps old: `∑_{t=0}^{T-k} q_{T,t} = β^k`. -/
theorem retained_weight (β : ℝ) {T k : ℕ} (hk : k ≤ T) :
    ∑ t ∈ range (T - k + 1), weight β T t = β ^ k := by
  rw [weight_partial_sum β (Nat.sub_le T k), Nat.sub_sub_self hk]

/-! ### A contraction tail bound and its `limsup` form -/

/-- Restart argument: if `a_{t+1} ≤ c (a_t + b_t)` with `0 ≤ c < 1` and eventually `b_t ≤ L`,
then eventually `a_t ≤ L'` for every `L' > c L/(1-c)`. -/
theorem eventually_le_of_contraction {a b : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrec : ∀ t, a (t + 1) ≤ c * (a t + b t)) {L : ℝ} (hb : ∀ᶠ t in atTop, b t ≤ L)
    {L' : ℝ} (hL' : c / (1 - c) * L < L') : ∀ᶠ t in atTop, a t ≤ L' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  set K := c / (1 - c) * L with hKdef
  have h1c : (1 - c) ≠ 0 := by linarith
  have hK : c * L = K - c * K := by rw [hKdef]; field_simp
  have hd : ∀ k, a (N + k) - K ≤ c ^ k * (a N - K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hrec (N + k)
      have hbk := hN (N + k) (by omega)
      have hcb : c * b (N + k) ≤ c * L := mul_le_mul_of_nonneg_left hbk hc0
      have hci := mul_le_mul_of_nonneg_left ih hc0
      rw [← add_assoc]
      calc a (N + k + 1) - K ≤ c * (a (N + k) - K) := by nlinarith
        _ ≤ c * (c ^ k * (a N - K)) := hci
        _ = c ^ (k + 1) * (a N - K) := by ring
  have hpow : Tendsto (fun k => c ^ k * (a N - K)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (a N - K)
  have hε : (0 : ℝ) < L' - K := by linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
  refine eventually_atTop.mpr ⟨N + M, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = N + k := ⟨t - N, by omega⟩
  have h1 := hd k
  have h2 := hM k (by omega)
  linarith

/-- Transfer of eventual bounds to `limsup` in `[0,∞]`: if every eventual bound `b_t ≤ L`
yields eventual bounds `a_t ≤ L'` for all `L' > K L`, then
`limsup a ≤ K · limsup b` (with `a, b` read in `ℝ≥0∞` through `ENNReal.ofReal`). -/
theorem limsup_ofReal_le_of_eventually {a b : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (H : ∀ L L' : ℝ, (∀ᶠ t in atTop, b t ≤ L) → K * L < L' → ∀ᶠ t in atTop, a t ≤ L') :
    limsup (fun t => ENNReal.ofReal (a t)) atTop
      ≤ ENNReal.ofReal K * limsup (fun t => ENNReal.ofReal (b t)) atTop := by
  set Lb := limsup (fun t => ENNReal.ofReal (b t)) atTop with hLbdef
  rw [limsup_le_iff]
  intro y hy
  have hX : ENNReal.ofReal K * Lb ≠ ⊤ := ne_top_of_lt hy
  have hK' : ENNReal.ofReal K ≠ 0 := by simpa using hK
  have hLb : Lb ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top hK'] at hX
    exact hX rfl
  by_cases hyt : y = ⊤
  · subst hyt
    exact Eventually.of_forall fun t => ENNReal.ofReal_lt_top
  set l := Lb.toReal with hl
  set Y := y.toReal with hY
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hXY : K * l < Y := by
    have : ENNReal.ofReal K * Lb = ENNReal.ofReal (K * l) := by
      rw [ENNReal.ofReal_mul hK.le, hl, ENNReal.ofReal_toReal hLb]
    rw [this] at hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hyt).mp hy
  set δ := (Y - K * l) / (2 * K) with hδdef
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hKδ : K * δ = (Y - K * l) / 2 := by rw [hδdef]; field_simp
  have hb : ∀ᶠ t in atTop, b t ≤ l + δ := by
    have hlt : Lb < ENNReal.ofReal (l + δ) := by
      calc Lb = ENNReal.ofReal l := (ENNReal.ofReal_toReal hLb).symm
        _ < ENNReal.ofReal (l + δ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt hlt] with t ht
    exact ((ENNReal.ofReal_lt_ofReal_iff'.mp ht).1).le
  have ha := H (l + δ) ((Y + K * (l + δ)) / 2) hb (by nlinarith)
  filter_upwards [ha] with t ht
  calc ENNReal.ofReal (a t) ≤ ENNReal.ofReal ((Y + K * (l + δ)) / 2) := ENNReal.ofReal_le_ofReal ht
    _ < ENNReal.ofReal Y := (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)
    _ = y := ENNReal.ofReal_toReal hyt

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_lag_succ_le {β : ℝ} (hβ0 : 0 ≤ β) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ‖lag β (online w₀ α u) (t + 1)‖
      ≤ β * (‖lag β (online w₀ α u) t‖ + ‖α t • u t‖) := by
  rw [lag_online_succ, norm_smul, Real.norm_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hβ0

lemma norm_update_le_lag {β : ℝ} (hβ0 : 0 < β) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ‖α t • u t‖ ≤ β⁻¹ * ‖lag β (online w₀ α u) (t + 1)‖ + ‖lag β (online w₀ α u) t‖ := by
  rw [tracking_inverse hβ0.ne' w₀ α u t]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ0.le)]

/-- First `limsup` relation in the proof of `thm:worst_case` (via `eq:tracking_restart`):
`limsup_t ‖w̃_t - w_t‖ ≤ β/(1-β) · limsup_t ‖α_t u_t‖`, in `[0,∞]`. -/
theorem lag_limsup_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) :
    limsup (fun t => ‖lag β (online w₀ α u) t‖ₑ) atTop
      ≤ ENNReal.ofReal (β / (1 - β)) * limsup (fun t => ‖α t • u t‖ₑ) atTop := by
  simp_rw [← ofReal_norm]
  refine limsup_ofReal_le_of_eventually (div_pos hβ0 (by linarith)) fun L L' hb hL' => ?_
  exact eventually_le_of_contraction hβ0.le hβ1 (norm_lag_succ_le hβ0.le w₀ α u) hb hL'

/-- `eq:tracking_limsup`: `limsup_t ‖α_t u_t‖ ≤ (1+β)/β · limsup_t ‖w̃_t - w_t‖`, in `[0,∞]`. -/
theorem update_limsup_le {β : ℝ} (hβ0 : 0 < β) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) :
    limsup (fun t => ‖α t • u t‖ₑ) atTop
      ≤ ENNReal.ofReal ((1 + β) / β) * limsup (fun t => ‖lag β (online w₀ α u) t‖ₑ) atTop := by
  simp_rw [← ofReal_norm]
  refine limsup_ofReal_le_of_eventually (div_pos (by linarith) hβ0) fun L L' hb hL' => ?_
  have hb1 : ∀ᶠ t in atTop, ‖lag β (online w₀ α u) (t + 1)‖ ≤ L :=
    (tendsto_add_atTop_nat 1).eventually hb
  filter_upwards [hb, hb1] with t ht ht1
  have h := norm_update_le_lag hβ0 w₀ α u t
  have : β⁻¹ * ‖lag β (online w₀ α u) (t + 1)‖ ≤ β⁻¹ * L :=
    mul_le_mul_of_nonneg_left ht1 (inv_nonneg.mpr hβ0.le)
  have hKL : (1 + β) / β * L = β⁻¹ * L + L := by field_simp
  linarith

/-- Lag under constant step increments `α_t u_t = g`: `w̃_t - w_t = β(1-β^t)/(1-β) g`. -/
theorem lag_const_increment {β : ℝ} (hβ1 : β ≠ 1) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (g : E)
    (hg : ∀ t, α t • u t = g) (t : ℕ) :
    lag β (online w₀ α u) t = (β * (1 - β ^ t) / (1 - β)) • g := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [lag_online_succ, ih, hg, smul_add, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring

/-- Lag under alternating step increments `α_t u_t = (-1)^t g`:
`w̃_t - w_t = (-1)^{t+1} β (1-(-β)^t)/(1+β) g`. -/
theorem lag_alt_increment {β : ℝ} (hβ1 : β ≠ -1) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (g : E)
    (hg : ∀ t, α t • u t = (-1 : ℝ) ^ t • g) (t : ℕ) :
    lag β (online w₀ α u) t = ((-1 : ℝ) ^ (t + 1) * β * (1 - (-β) ^ t) / (1 + β)) • g := by
  have h1 : (1 + β) ≠ 0 := by
    intro h; exact hβ1 (by linarith)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [lag_online_succ, ih, hg, ← add_smul, smul_smul]
    congr 1
    field_simp
    ring

/-- Constant step increments attain the upper lag constant: for `α_t u_t = g`,
`‖w̃_t - w_t‖ → β‖g‖/(1-β)`, and
`limsup ‖w̃_t - w_t‖ = β/(1-β) · limsup ‖α_t u_t‖` with equality. -/
theorem lag_limsup_const {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) (g : E) (hg : ∀ t, α t • u t = g) :
    Tendsto (fun t => ‖lag β (online w₀ α u) t‖) atTop (𝓝 (β / (1 - β) * ‖g‖)) ∧
    limsup (fun t => ‖lag β (online w₀ α u) t‖ₑ) atTop
      = ENNReal.ofReal (β / (1 - β)) * limsup (fun t => ‖α t • u t‖ₑ) atTop := by
  have h1 : 0 < 1 - β := by linarith
  have hnorm : ∀ t, ‖lag β (online w₀ α u) t‖ = β * (1 - β ^ t) / (1 - β) * ‖g‖ := by
    intro t
    rw [lag_const_increment hβ1.ne w₀ α u g hg, norm_smul, Real.norm_of_nonneg]
    have : β ^ t ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    exact div_nonneg (mul_nonneg hβ0.le (by linarith)) h1.le
  have hlim : Tendsto (fun t => ‖lag β (online w₀ α u) t‖) atTop (𝓝 (β / (1 - β) * ‖g‖)) := by
    simp_rw [hnorm]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
    have := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul β).div_const
      (1 - β)).mul_const ‖g‖
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  refine ⟨hlim, ?_⟩
  simp_rw [hg]
  rw [limsup_const, ← ofReal_norm g, ← ENNReal.ofReal_mul (div_pos hβ0 h1).le]
  simp_rw [← ofReal_norm]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq

/-- Alternating step increments attain the lower lag constant in `eq:tracking_limsup`:
for `α_t u_t = (-1)^t g`, `‖w̃_t - w_t‖ → β‖g‖/(1+β)`, and
`limsup ‖α_t u_t‖ = (1+β)/β · limsup ‖w̃_t - w_t‖` with equality. -/
theorem update_limsup_alternating {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) (g : E) (hg : ∀ t, α t • u t = (-1 : ℝ) ^ t • g) :
    Tendsto (fun t => ‖lag β (online w₀ α u) t‖) atTop (𝓝 (β / (1 + β) * ‖g‖)) ∧
    limsup (fun t => ‖α t • u t‖ₑ) atTop
      = ENNReal.ofReal ((1 + β) / β) * limsup (fun t => ‖lag β (online w₀ α u) t‖ₑ) atTop := by
  have h1 : 0 < 1 + β := by linarith
  have hnorm : ∀ t, ‖lag β (online w₀ α u) t‖ = β * |1 - (-β) ^ t| / (1 + β) * ‖g‖ := by
    intro t
    rw [lag_alt_increment (by linarith) w₀ α u g hg, norm_smul, Real.norm_eq_abs, abs_div,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hβ0,
      abs_of_pos h1]
  have hlim : Tendsto (fun t => ‖lag β (online w₀ α u) t‖) atTop (𝓝 (β / (1 + β) * ‖g‖)) := by
    simp_rw [hnorm]
    have hp : Tendsto (fun t : ℕ => (-β) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_neg, abs_of_pos hβ0]; exact hβ1)
    have := (((((tendsto_const_nhds (x := (1 : ℝ))).sub hp).abs).const_mul β).div_const
      (1 + β)).mul_const ‖g‖
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  refine ⟨hlim, ?_⟩
  have hu : ∀ t, ‖α t • u t‖ₑ = ‖g‖ₑ := by
    intro t
    rw [hg, eNorm_smul, ← ofReal_norm ((-1 : ℝ) ^ t), norm_pow, norm_neg, norm_one, one_pow,
      ENNReal.ofReal_one, one_mul]
  simp_rw [hu]
  rw [limsup_const]
  have hL : limsup (fun t => ‖lag β (online w₀ α u) t‖ₑ) atTop
      = ENNReal.ofReal (β / (1 + β) * ‖g‖) := by
    simp_rw [← ofReal_norm]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq
  rw [hL, ← ENNReal.ofReal_mul (div_pos h1 hβ0).le, ← ofReal_norm g]
  congr 1
  field_simp

/-- "Hence `w̃_t - w_t → 0` if and only if `α_t u_t → 0`" (proof of `thm:worst_case`),
for `0 < β < 1`. -/
theorem lag_tendsto_zero_iff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) :
    Tendsto (fun t => lag β (online w₀ α u) t) atTop (𝓝 0)
      ↔ Tendsto (fun t => α t • u t) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    have h1 := h.comp (tendsto_add_atTop_nat 1)
    have hsum := (h1.const_mul β⁻¹).add h
    simp only [mul_zero, add_zero] at hsum
    exact squeeze_zero (fun _ => norm_nonneg _) (norm_update_le_lag hβ0 w₀ α u) hsum
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
      lt_of_lt_of_le ha (norm_nonneg _), fun ε hε => ?_⟩
    have h1 : 0 < 1 - β := by linarith
    set δ := ε * (1 - β) / (2 * β) with hδ
    have hδpos : 0 < δ := by positivity
    have hb : ∀ᶠ t in atTop, ‖α t • u t‖ ≤ δ :=
      (h.eventually (gt_mem_nhds hδpos)).mono fun _ ht => ht.le
    have hK : β / (1 - β) * δ < ε / 2 + ε / 4 := by
      rw [hδ]; field_simp; nlinarith
    filter_upwards [eventually_le_of_contraction hβ0.le hβ1 (norm_lag_succ_le hβ0.le w₀ α u)
      hb hK] with t ht
    exact lt_of_le_of_lt ht (by linarith)

end Normed

/-! ### Sharpness of the domain bound -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The profile `m_t = min{D, G ∑_{s=t}^{T-1} α_s}` of the sharpness example. -/
def domainProfile (D G : ℝ) (α : ℕ → ℝ) (T t : ℕ) : ℝ := min D (G * ∑ s ∈ Ico t T, α s)

lemma domainProfile_nonneg {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) {α : ℕ → ℝ}
    (hα : ∀ t, 0 ≤ α t) (T t : ℕ) : 0 ≤ domainProfile D G α T t :=
  le_min hD (mul_nonneg hG (sum_nonneg fun s _ => hα s))

lemma domainProfile_le {D G : ℝ} (α : ℕ → ℝ) (T t : ℕ) : domainProfile D G α T t ≤ D :=
  min_le_left _ _

lemma domainProfile_of_le {D G : ℝ} (hD : 0 ≤ D) (α : ℕ → ℝ) {T t : ℕ} (ht : T ≤ t) :
    domainProfile D G α T t = 0 := by
  simp [domainProfile, Ico_eq_empty_of_le ht, hD]

lemma domainProfile_step {D G : ℝ} (hG : 0 ≤ G) {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (T t : ℕ) :
    0 ≤ domainProfile D G α T t - domainProfile D G α T (t + 1) ∧
    domainProfile D G α T t - domainProfile D G α T (t + 1) ≤ G * α t := by
  unfold domainProfile
  by_cases ht : t < T
  · have hsplit : ∑ s ∈ Ico t T, α s = α t + ∑ s ∈ Ico (t + 1) T, α s :=
      sum_eq_sum_Ico_succ_bot ht α
    rw [hsplit, mul_add]
    have hGa : 0 ≤ G * α t := mul_nonneg hG (hα t)
    constructor
    · exact sub_nonneg.mpr (min_le_min_left _ (by linarith))
    · have : min D (G * α t + G * ∑ s ∈ Ico (t + 1) T, α s)
          ≤ min D (G * ∑ s ∈ Ico (t + 1) T, α s) + G * α t := by
        rcases le_total D (G * ∑ s ∈ Ico (t + 1) T, α s) with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
      linarith
  · replace ht := not_lt.mp ht
    rw [Ico_eq_empty_of_le ht, Ico_eq_empty_of_le (by omega : T ≤ t + 1)]
    simp only [sum_empty, mul_zero, sub_self, le_refl, true_and]
    exact mul_nonneg hG (hα t)

/-- Sharpness of the first bound in `eq:tracking_domain_bound` (proof of `thm:worst_case`).
Let `0 ≤ β ≤ 1`, `G, D ≥ 0`, `α_t > 0`, `T ≥ 1` and `‖e‖ = 1`. With
`m_t = min{D, G∑_{s=t}^{T-1} α_s}` and `u_t = α_t⁻¹ (m_t - m_{t+1}) e`, the online trajectory
started at `m_0 e` is `w_t = m_t e`. It satisfies `‖u_t‖ ≤ G` for all `t`, stays in
`W = [0,D]e`, which has diameter at most `D`, and attains
`‖w̃_T - w_T‖ = ∑_{t=0}^{T-1} q_{T,t} min{D, G∑_{s=t}^{T-1} α_s}`. -/
theorem domain_bound_sharp {β G D : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (T : ℕ) {e : E} (he : ‖e‖ = 1) :
    let m := domainProfile D G α T
    let u : ℕ → E := fun t => ((α t)⁻¹ * (m t - m (t + 1))) • e
    let W : Set E := (fun r : ℝ => r • e) '' Set.Icc 0 D
    (∀ t, online (m 0 • e) α u t = m t • e) ∧
    (∀ t, ‖u t‖ ≤ G) ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D) ∧
    (∀ t, online (m 0 • e) α u t ∈ W) ∧
    (0 ≤ β → β ≤ 1 →
      ‖lag β (online (m 0 • e) α u) T‖ = ∑ t ∈ range T, weight β T t * m t) := by
  intro m u W
  have hα' : ∀ t, 0 ≤ α t := fun t => (hα t).le
  have hw : ∀ t, online (m 0 • e) α u t = m t • e := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [online_succ, ih]
      simp only [u, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ (hα t).ne', one_mul, ← sub_smul]
      congr 1; ring
  refine ⟨hw, fun t => ?_, ?_, fun t => ?_, fun hβ0 hβ1 => ?_⟩
  · obtain ⟨h0, h1⟩ := domainProfile_step (D := D) hG hα' T t
    simp only [u]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hα t),
      abs_of_nonneg h0, inv_mul_le_iff₀ (hα t), mul_comm]
    exact h1
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
    obtain ⟨hr0, hr1⟩ := hr
    obtain ⟨hr0', hr1'⟩ := hr'
    constructor <;> linarith
  · rw [hw]
    exact ⟨m t, ⟨domainProfile_nonneg hD hG hα' T t, domainProfile_le α T t⟩, rfl⟩
  · have hq : ∀ t, 0 ≤ weight β T t := weight_nonneg hβ0 hβ1 T
    have hmT : m T = 0 := domainProfile_of_le hD α le_rfl
    rw [lag_eq_weighted_diff]
    have : ∑ t ∈ range T, weight β T t • (online (m 0 • e) α u t - online (m 0 • e) α u T)
        = (∑ t ∈ range T, weight β T t * m t) • e := by
      rw [sum_smul]
      refine sum_congr rfl fun t _ => ?_
      rw [hw, hw, hmT, zero_smul, sub_zero, smul_smul]
    rw [this, norm_smul, he, mul_one, Real.norm_of_nonneg]
    exact sum_nonneg fun t _ => mul_nonneg (hq t) (domainProfile_nonneg hD hG hα' T t)

end Domain

end

end EMA
