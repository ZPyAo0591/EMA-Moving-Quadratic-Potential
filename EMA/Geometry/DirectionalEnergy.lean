/-
`lem:directional_energy` (appendix E): directional energy identity and the spectral family
`eq:geometry_spectral_family`.

* `sos_identity` : the scalar sum-of-squares identity behind `eq:geometry_chebyshev` and
  `eq:geometry_sos`, for any `b`, `c`, any `s` with `s_0 = 0`, `s_{t+1} + s_{t-1} = 2c s_t`
  and `s_1,…,s_T ≠ 0`, and any `y` with `y_0 = 0`.
* `inner_updateEnergy_eq`, `inner_histCov_eq` : `vᵀE_Tv` and `vᵀΣ_Tv` through
  `y_t = β^{(T-t)/2} ⟪v, w̃_t - w_t⟫`.
* `directional_identity` : `vᵀE_Tv = vᵀ L_c v + (1-β)/√β · SOS`, where `L_c` is the left side
  of `eq:geometry_spectral_family`.
* `directional_energy` : the lemma.
-/
import EMA.Auxiliary.Chebyshev
import EMA.Geometry.HistoricalCovariance

namespace EMA

open Finset Real

noncomputable section

/-- Scalar sum-of-squares identity (`eq:geometry_chebyshev` + `eq:geometry_sos`, scalar form). -/
theorem sos_identity (b c : ℝ) (s y : ℕ → ℝ) (hs0 : s 0 = 0)
    (hrec : ∀ n, s (n + 2) = 2 * c * s (n + 1) - s n) (hy0 : y 0 = 0) :
    ∀ T, 1 ≤ T → (∀ t, 1 ≤ t → t ≤ T → s t ≠ 0) →
      ∑ t ∈ range T, (y (t + 1) - b * y t) ^ 2
        = (1 + b ^ 2 - 2 * b * c) * ∑ t ∈ range T, y (t + 1) ^ 2
          + (b * (s (T + 1) / s T) - b ^ 2) * y T ^ 2
          + b * ∑ t ∈ Ico 1 T, s t * s (t + 1) * (y (t + 1) / s (t + 1) - y t / s t) ^ 2 := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base =>
    intro hs
    have h1 := hs 1 le_rfl le_rfl
    have h2 : s 2 = 2 * c * s 1 := by rw [hrec 0, hs0]; ring
    simp only [range_one, sum_singleton, zero_add, hy0, Ico_self, sum_empty, mul_zero, add_zero,
      h2]
    field_simp
    ring
  | succ T hT ih =>
    intro hs
    have ih := ih fun t h1 h2 => hs t h1 (by omega)
    have hT0 := hs T hT (by omega)
    have hT1 := hs (T + 1) (by omega) le_rfl
    rw [sum_range_succ, sum_range_succ, sum_Ico_succ_top hT, ih, hrec T]
    field_simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ) :
    ∑ t ∈ Icc 1 T, f t = ∑ t ∈ range T, f (t + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- `vᵀ E_T v = (1-β) ∑_{t<T} α_t² β^{T-t} ⟪v, u_t⟫²`. -/
lemma inner_updateEnergy_apply (β : ℝ) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (updateEnergy β α u T v)
      = (1 - β) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * inner ℝ v (u t) ^ 2 := by
  simp only [updateEnergy, _root_.smul_apply, sum_apply, inner_smul_right, inner_sum,
    inner_outer_self]

/-- The rescaled directional lags `y_t = β^{(T-t)/2} ⟪v, w̃_t - w_t⟫ = (√β)^{T-t} ⟪v, ℓ_t⟫`. -/
def dirY (β : ℝ) (w : ℕ → E) (T : ℕ) (v : E) (t : ℕ) : ℝ :=
  √β ^ (T - t) * inner ℝ v (lag β w t)

lemma dirY_zero (β : ℝ) (w : ℕ → E) (T : ℕ) (v : E) : dirY β w T v 0 = 0 := by
  simp [dirY]

lemma dirY_self (β : ℝ) (w : ℕ → E) (T : ℕ) (v : E) :
    dirY β w T v T = inner ℝ v (lag β w T) := by
  simp [dirY]

/-- `y_{t+1} - √β y_t = α_t β^{(T-t+1)/2} ⟪v, u_t⟫` for `t < T`. -/
lemma dirY_step {β : ℝ} (hβ : 0 ≤ β) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T t : ℕ} (ht : t < T)
    (v : E) :
    dirY β (online w₀ α u) T v (t + 1) - √β * dirY β (online w₀ α u) T v t
      = √β ^ (T - t + 1) * (α t * inner ℝ v (u t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ht
  unfold dirY
  rw [lag_online_succ, inner_smul_right, inner_add_right, inner_smul_right,
    show t + k + 1 - (t + 1) = k by omega, show t + k + 1 - t = k + 1 by omega]
  have hb : √β ^ 2 = β := sq_sqrt hβ
  linear_combination
    (-(√β ^ k * (inner ℝ v (lag β (online w₀ α u) t) + α t * inner ℝ v (u t)))) * hb

/-- `vᵀ E_T v = (1-β)/β ∑_{t<T} (y_{t+1} - √β y_t)²` (`β > 0`). -/
theorem inner_updateEnergy_eq {β : ℝ} (hβ : 0 < β) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (T : ℕ)
    (v : E) :
    inner ℝ v (updateEnergy β α u T v)
      = ((1 - β) / β) * ∑ t ∈ range T,
          (dirY β (online w₀ α u) T v (t + 1) - √β * dirY β (online w₀ α u) T v t) ^ 2 := by
  rw [inner_updateEnergy_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [dirY_step hβ.le w₀ α u (mem_range.mp ht) v, mul_pow, ← pow_mul,
    show (T - t + 1) * 2 = 2 * (T - t) + 2 by ring, pow_add, pow_mul, sq_sqrt hβ.le]
  field_simp

/-- `vᵀ Σ_T v = (1-β)/β ∑_{t=1}^T y_t²` (`β > 0`). -/
theorem inner_histCov_eq {β : ℝ} (hβ : 0 < β) (w : ℕ → E) (T : ℕ) (v : E) :
    inner ℝ v (histCov β w T v)
      = ((1 - β) / β) * ∑ t ∈ range T, dirY β w T v (t + 1) ^ 2 := by
  rw [inner_histCov_lag hβ.ne', sum_Icc_one_eq_sum_range]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [dirY, mul_pow, ← pow_mul, mul_comm (T - (t + 1)) 2, pow_mul, sq_sqrt hβ.le]

/-- Left side of `eq:geometry_spectral_family`:
`(1+β-2√β c) Σ_T + (1-β)/√β (s_{T+1}/s_T - √β) (w̃_T - w_T)(w̃_T - w_T)ᵀ`. -/
def spectralFamily (β c : ℝ) (w : ℕ → E) (T : ℕ) : E →L[ℝ] E :=
  (1 + β - 2 * √β * c) • histCov β w T
    + ((1 - β) / √β * (chebS c (T + 1) / chebS c T - √β)) • outer (lag β w T)

lemma isSymm_spectralFamily (β c : ℝ) (w : ℕ → E) (T : ℕ) :
    IsSymm (spectralFamily β c w T) :=
  isSymm_add (isSymm_smul _ (isSymm_histCov _ _ _)) (isSymm_smul _ (isSymm_outer _))

/-- The sum of squares in `eq:geometry_sos`. -/
def dirSOS (β c : ℝ) (w : ℕ → E) (T : ℕ) (v : E) : ℝ :=
  ∑ t ∈ Ico 1 T, chebS c t * chebS c (t + 1)
    * (dirY β w T v (t + 1) / chebS c (t + 1) - dirY β w T v t / chebS c t) ^ 2

/-- `eq:geometry_sos`: `vᵀ E_T v = vᵀ L_c v + (1-β)/√β · SOS` whenever `s_1,…,s_T ≠ 0`. -/
theorem directional_identity {β : ℝ} (hβ : 0 < β) (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) {T : ℕ}
    (hT : 1 ≤ T) (c : ℝ) (hs : ∀ t, 1 ≤ t → t ≤ T → chebS c t ≠ 0) (v : E) :
    inner ℝ v (updateEnergy β α u T v)
      = inner ℝ v (spectralFamily β c (online w₀ α u) T v)
        + (1 - β) / √β * dirSOS β c (online w₀ α u) T v := by
  have hb : 0 < √β := sqrt_pos.mpr hβ
  have hb2 : √β ^ 2 = β := sq_sqrt hβ.le
  have key := sos_identity (√β) c (chebS c) (dirY β (online w₀ α u) T v) (chebS_zero c)
    (chebS_succ_succ c) (dirY_zero β _ T v) T hT hs
  rw [inner_updateEnergy_eq hβ w₀ α u T v, key]
  simp only [spectralFamily, _root_.add_apply, _root_.smul_apply, inner_add_right,
    inner_smul_right, inner_outer_self, inner_histCov_eq hβ, ← dirY_self β (online w₀ α u) T v]
  unfold dirSOS
  generalize ∑ t ∈ range T, dirY β (online w₀ α u) T v (t + 1) ^ 2 = A
  generalize dirY β (online w₀ α u) T v T = Y
  generalize ∑ t ∈ Ico 1 T, chebS c t * chebS c (t + 1) * (dirY β (online w₀ α u) T v (t + 1)
    / chebS c (t + 1) - dirY β (online w₀ α u) T v t / chebS c t) ^ 2 = S
  generalize chebS c (T + 1) / chebS c T = r
  generalize √β = b at hb hb2 ⊢
  subst hb2
  field_simp

/-- `β^{(t-T)/2} · (√β)^{T-t} = 1` for `β > 0`, `t ≤ T`. -/
lemma rpow_half_mul_sqrt_pow {β : ℝ} (hβ : 0 < β) {t T : ℕ} (ht : t ≤ T) :
    β ^ (((t : ℝ) - T) / 2) * √β ^ (T - t) = 1 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hβ.le, ← rpow_add hβ, Nat.cast_sub ht]
  convert rpow_zero β using 2
  ring

/-- Vanishing of the sum of squares when all `s_t s_{t+1}` have one strict sign. -/
lemma sos_eq_zero_iff (s y : ℕ → ℝ) (T : ℕ)
    (hsign : (∀ t ∈ Ico 1 T, 0 < s t * s (t + 1)) ∨ (∀ t ∈ Ico 1 T, s t * s (t + 1) < 0)) :
    ∑ t ∈ Ico 1 T, s t * s (t + 1) * (y (t + 1) / s (t + 1) - y t / s t) ^ 2 = 0 ↔
      ∀ t ∈ Ico 1 T, y (t + 1) / s (t + 1) = y t / s t := by
  rcases hsign with h | h
  · rw [sum_eq_zero_iff_of_nonneg fun t ht => mul_nonneg (h t ht).le (sq_nonneg _)]
    refine forall₂_congr fun t ht => ?_
    rw [mul_eq_zero, or_iff_right (h t ht).ne', sq_eq_zero_iff, sub_eq_zero]
  · rw [sum_eq_zero_iff_of_nonpos fun t ht => mul_nonpos_of_nonpos_of_nonneg (h t ht).le
      (sq_nonneg _)]
    refine forall₂_congr fun t ht => ?_
    rw [mul_eq_zero, or_iff_right (h t ht).ne, sq_eq_zero_iff, sub_eq_zero]

/-- Constant ratios `y_t / s_t` on `1 ≤ t ≤ T` iff `y_t = κ s_t` there (`s_t ≠ 0`). -/
lemma ratio_const_iff (s y : ℕ → ℝ) (T : ℕ) (hs : ∀ t, 1 ≤ t → t ≤ T → s t ≠ 0) :
    (∀ t ∈ Ico 1 T, y (t + 1) / s (t + 1) = y t / s t) ↔
      ∃ κ : ℝ, ∀ t, 1 ≤ t → t ≤ T → y t = κ * s t := by
  constructor
  · intro h
    refine ⟨y 1 / s 1, fun t ht1 htT => ?_⟩
    have : y t / s t = y 1 / s 1 := by
      induction t, ht1 using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        rw [h t (mem_Ico.mpr ⟨ht, by omega⟩)]
        exact ih (by omega)
    rw [← this]; field_simp [hs t ht1 htT]
  · rintro ⟨κ, hκ⟩ t ht
    obtain ⟨h1, h2⟩ := mem_Ico.mp ht
    rw [hκ t h1 h2.le, hκ (t + 1) (by omega) (by omega)]
    field_simp [hs t h1 h2.le, hs (t + 1) (by omega) (by omega)]

/-- **`lem:directional_energy`** (appendix E). `E` is any real inner product space (paper `ℝ^d`),
`0 < β < 1`, the online trajectory `w = online w₀ α u` with arbitrary real `α_t` and updates
`u_t`, `T ≥ 1`, `c ∈ ℝ`, and `s_t = chebS c t`. Clauses:
(1) if `c > cos(π/T)`: `s_1,…,s_T > 0` and `L_c ⪯ E_T` (`eq:geometry_spectral_family`);
(2) if `c < -cos(π/T)`: `E_T ⪯ L_c`;
(3) in both cases, for every `v`: `vᵀ L_c v = vᵀ E_T v` iff there is `κ` with
`⟪v, w̃_t - w_t⟫ = κ β^{(t-T)/2} s_t` for `1 ≤ t ≤ T`.
Here `L_c = spectralFamily β c w T`
`= (1+β-2√βc) Σ_T + (1-β)/√β (s_{T+1}/s_T - √β) (w̃_T - w_T)(w̃_T - w_T)ᵀ` and `⪯` is the
Loewner order. -/
theorem directional_energy {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) (c : ℝ) :
    (cos (π / T) < c →
      (∀ t, 1 ≤ t → t ≤ T → 0 < chebS c t) ∧
        spectralFamily β c (online w₀ α u) T ≤ updateEnergy β α u T) ∧
    (c < -cos (π / T) → updateEnergy β α u T ≤ spectralFamily β c (online w₀ α u) T) ∧
    ((cos (π / T) < c ∨ c < -cos (π / T)) → ∀ v : E,
      (inner ℝ v (spectralFamily β c (online w₀ α u) T v)
          = inner ℝ v (updateEnergy β α u T v) ↔
        ∃ κ : ℝ, ∀ t, 1 ≤ t → t ≤ T →
          inner ℝ v (lag β (online w₀ α u) t) = κ * β ^ (((t : ℝ) - T) / 2) * chebS c t)) := by
  set w := online w₀ α u
  have hb : 0 < √β := sqrt_pos.mpr hβ0
  have hcoef : 0 < (1 - β) / √β := div_pos (by linarith) hb
  -- positivity of `s_t` and sign of `s_t s_{t+1}` in both regimes
  have pos_case : cos (π / T) < c → ∀ t, 1 ≤ t → t ≤ T → 0 < chebS c t :=
    fun hc t h1 h2 => chebS_pos hT hc h1 h2
  have neg_case : c < -cos (π / T) → ∀ t, 1 ≤ t → t ≤ T →
      0 < (-1) ^ (t + 1) * chebS c t := by
    intro hc t h1 h2
    have := chebS_pos hT (c := -c) (by linarith) h1 h2
    rwa [chebS_neg] at this
  have hs_ne : (cos (π / T) < c ∨ c < -cos (π / T)) → ∀ t, 1 ≤ t → t ≤ T → chebS c t ≠ 0 := by
    rintro (hc | hc) t h1 h2
    · exact (pos_case hc t h1 h2).ne'
    · intro h0; have := neg_case hc t h1 h2; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have pos_prod : cos (π / T) < c → ∀ t ∈ Ico 1 T, 0 < chebS c t * chebS c (t + 1) := by
    intro hc t ht
    obtain ⟨h1, h2⟩ := mem_Ico.mp ht
    exact mul_pos (pos_case hc t h1 h2.le) (pos_case hc (t + 1) (by omega) h2)
  have neg_prod : c < -cos (π / T) → ∀ t ∈ Ico 1 T, chebS c t * chebS c (t + 1) < 0 := by
    intro hc t ht
    obtain ⟨h1, h2⟩ := mem_Ico.mp ht
    have p1 := neg_case hc t h1 h2.le
    have p2 := neg_case hc (t + 1) (by omega) h2
    have hsq : ((-1 : ℝ) ^ (t + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have : (-1 : ℝ) ^ (t + 1) * chebS c t * ((-1) ^ (t + 1 + 1) * chebS c (t + 1))
        = -(chebS c t * chebS c (t + 1)) := by
      rw [pow_succ (-1 : ℝ) (t + 1)]
      linear_combination (-(chebS c t * chebS c (t + 1))) * hsq
    have := mul_pos p1 p2
    linarith
  have hsign : (cos (π / T) < c ∨ c < -cos (π / T)) →
      (∀ t ∈ Ico 1 T, 0 < chebS c t * chebS c (t + 1)) ∨
        (∀ t ∈ Ico 1 T, chebS c t * chebS c (t + 1) < 0) := by
    rintro (hc | hc)
    · exact Or.inl (pos_prod hc)
    · exact Or.inr (neg_prod hc)
  have hid := fun hc => directional_identity hβ0 w₀ α u hT c (hs_ne hc)
  refine ⟨fun hc => ⟨pos_case hc, ?_⟩, fun hc => ?_, fun hc v => ?_⟩
  · rw [loewner_le_iff (isSymm_spectralFamily _ _ _ _) (isSymm_updateEnergy _ _ _ _)]
    intro v
    rw [hid (Or.inl hc) v]
    have : 0 ≤ dirSOS β c w T v := by
      unfold dirSOS
      exact sum_nonneg fun t ht => mul_nonneg (pos_prod hc t ht).le (sq_nonneg _)
    nlinarith
  · rw [loewner_le_iff (isSymm_updateEnergy _ _ _ _) (isSymm_spectralFamily _ _ _ _)]
    intro v
    rw [hid (Or.inr hc) v]
    have : dirSOS β c w T v ≤ 0 := by
      unfold dirSOS
      exact sum_nonpos fun t ht =>
        mul_nonpos_of_nonpos_of_nonneg (neg_prod hc t ht).le (sq_nonneg _)
    nlinarith
  · rw [hid hc v]
    constructor
    · intro heq
      have h0 : dirSOS β c w T v = 0 := by
        have : (1 - β) / √β * dirSOS β c w T v = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hcoef.ne'
      unfold dirSOS at h0
      rw [sos_eq_zero_iff _ _ T (hsign hc), ratio_const_iff _ _ T (hs_ne hc)] at h0
      obtain ⟨κ, hκ⟩ := h0
      refine ⟨κ, fun t h1 h2 => ?_⟩
      have h := hκ t h1 h2
      unfold dirY at h
      have hr := rpow_half_mul_sqrt_pow hβ0 h2
      calc inner ℝ v (lag β w t)
          = (β ^ (((t : ℝ) - T) / 2) * √β ^ (T - t)) * inner ℝ v (lag β w t) := by
            rw [hr, one_mul]
        _ = β ^ (((t : ℝ) - T) / 2) * (κ * chebS c t) := by rw [mul_assoc, h]
        _ = κ * β ^ (((t : ℝ) - T) / 2) * chebS c t := by ring
    · rintro ⟨κ, hκ⟩
      have h0 : dirSOS β c w T v = 0 := by
        unfold dirSOS
        rw [sos_eq_zero_iff _ _ T (hsign hc), ratio_const_iff _ _ T (hs_ne hc)]
        refine ⟨κ, fun t h1 h2 => ?_⟩
        unfold dirY
        rw [hκ t h1 h2]
        have hr := rpow_half_mul_sqrt_pow hβ0 h2
        calc √β ^ (T - t) * (κ * β ^ (((t : ℝ) - T) / 2) * chebS c t)
            = (β ^ (((t : ℝ) - T) / 2) * √β ^ (T - t)) * (κ * chebS c t) := by ring
          _ = κ * chebS c t := by rw [hr, one_mul]
      rw [h0, mul_zero, add_zero]

end

end EMA
