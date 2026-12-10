/-
`thm:geometry_energy` (appendix C): sharp finite-time directional dispersion.

* `geometry_spectral_upper` / `geometry_spectral_lower` : `eq:geometry_spectral`.
* `spectral_attained` : for every `c` in either regime of `lem:directional_energy`, constant
  `α > 0` and `G > 0`, there is a bounded-update history whose directional bound is attained
  at a direction `e` with `eᵀΣ_Te > 0` (the paper's construction through `eq:tracking_inverse`).
* `spectral_upper_optimal` / `spectral_lower_optimal` : optimality of both constants.
* `geometry_energy_bounds` : `eq:geometry_energy_bounds`.
* `geometry_energy_bounds_optimal` : the uniform constants are optimal (`θ_T, θ'_T → 0`).
* `geometry_energy` : the assembled theorem.
-/
import EMA.Geometry.DirectionalEnergy
import EMA.Geometry.SpectralRoots

namespace EMA

open Finset Real Filter Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sqrt_lt_one_of_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : √β < 1 := by
  have := Real.sqrt_lt_sqrt hβ0.le hβ1
  rwa [Real.sqrt_one] at this

lemma one_sub_sqrt_sq {β : ℝ} (hβ0 : 0 ≤ β) : (1 - √β) ^ 2 = 1 + β - 2 * √β := by
  have := sq_sqrt hβ0; nlinarith

lemma one_add_sqrt_sq {β : ℝ} (hβ0 : 0 ≤ β) : (1 + √β) ^ 2 = 1 + β + 2 * √β := by
  have := sq_sqrt hβ0; nlinarith

/-- `1 + β - 2√β c > 0` for `c ≤ 1`, `0 < β < 1`. -/
lemma spec_const_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {c : ℝ} (hc : c ≤ 1) :
    0 < 1 + β - 2 * √β * c := by
  have hb := sqrt_pos.mpr hβ0
  have hb1 := sqrt_lt_one_of_lt hβ0 hβ1
  have h := one_sub_sqrt_sq hβ0.le
  have : 0 < (1 - √β) ^ 2 := pow_pos (by linarith) 2
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hc)]

lemma ratio_root_minus {β : ℝ} {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / T))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0) :
    chebS (cos θ) (T + 1) / chebS (cos θ) T = √β :=
  ratio_of_root hT hθ.1 hθ.2 (by linarith)

lemma ratio_root_plus {β : ℝ} {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / T))
    (hroot : sin ((T + 1) * θ) + √β * sin (T * θ) = 0) :
    chebS (-cos θ) (T + 1) / chebS (-cos θ) T = √β := by
  have h := ratio_of_root hT hθ.1 hθ.2 (σb := -√β) (by linarith)
  have hne : ((-1 : ℝ) ^ (T + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [chebS_neg, chebS_neg, pow_succ (-1 : ℝ) (T + 1), mul_assoc, mul_div_mul_left _ _ hne,
    neg_one_mul, neg_div, h, neg_neg]

/-- `L_c = (1+β-2√βc) Σ_T` when the terminal coefficient vanishes. -/
lemma spectralFamily_of_ratio {β c : ℝ} (w : ℕ → E) {T : ℕ}
    (h : chebS c (T + 1) / chebS c T = √β) :
    spectralFamily β c w T = (1 + β - 2 * √β * c) • histCov β w T := by
  simp [spectralFamily, h]

lemma inner_updateEnergy_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (α : ℕ → ℝ) (u : ℕ → E)
    (T : ℕ) (v : E) :
    0 ≤ inner ℝ v (updateEnergy β α u T v) := by
  rw [inner_updateEnergy_apply]
  exact mul_nonneg (by linarith) (sum_nonneg fun t _ => by positivity)

/-- Upper half of `eq:geometry_spectral`. -/
theorem geometry_spectral_upper {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / T))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0) :
    histCov β (online w₀ α u) T ≤ (1 + β - 2 * √β * cos θ)⁻¹ • updateEnergy β α u T := by
  have hc := cos_pi_div_lt_cos hT hθ.1 hθ.2
  have hL := ((directional_energy hβ0 hβ1 w₀ α u hT (cos θ)).1 hc).2
  rw [spectralFamily_of_ratio _ (ratio_root_minus hT hθ hroot)] at hL
  have hk := spec_const_pos hβ0 hβ1 (cos_le_one θ)
  rw [loewner_le_iff (isSymm_smul _ (isSymm_histCov _ _ _)) (isSymm_updateEnergy _ _ _ _)] at hL
  rw [loewner_le_iff (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))]
  intro v
  have := hL v
  simp only [_root_.smul_apply, inner_smul_right] at this ⊢
  rw [le_inv_mul_iff₀ hk]
  exact this

/-- Lower half of `eq:geometry_spectral`. -/
theorem geometry_spectral_lower {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / T))
    (hroot : sin ((T + 1) * θ) + √β * sin (T * θ) = 0) :
    (1 + β + 2 * √β * cos θ)⁻¹ • updateEnergy β α u T ≤ histCov β (online w₀ α u) T := by
  have hc : -cos θ < -cos (π / T) := neg_lt_neg (cos_pi_div_lt_cos hT hθ.1 hθ.2)
  have hL := (directional_energy hβ0 hβ1 w₀ α u hT (-cos θ)).2.1 hc
  rw [spectralFamily_of_ratio _ (ratio_root_plus hT hθ hroot)] at hL
  have hk : 0 < 1 + β + 2 * √β * cos θ := by
    have := spec_const_pos hβ0 hβ1 (c := -cos θ) (by linarith [neg_one_le_cos θ]); linarith
  have hk' : 1 + β - 2 * √β * -cos θ = 1 + β + 2 * √β * cos θ := by ring
  rw [hk', loewner_le_iff (isSymm_updateEnergy _ _ _ _) (isSymm_smul _ (isSymm_histCov _ _ _))]
    at hL
  rw [loewner_le_iff (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) (isSymm_histCov _ _ _)]
  intro v
  have := hL v
  simp only [_root_.smul_apply, inner_smul_right] at this ⊢
  rw [inv_mul_le_iff₀ hk]
  exact this

/-- Attainment: the paper's construction `w̃_t - w_t = κ β^{(t-T)/2} s_t u` with constant
`α_t = α` and `‖u_t‖ ≤ G`, through `eq:tracking_inverse`. -/
theorem spectral_attained [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E)
    {α G : ℝ} (hα : 0 < α) (hG : 0 < G) {T : ℕ} (hT : 1 ≤ T) {c : ℝ}
    (hc : cos (π / T) < c ∨ c < -cos (π / T)) :
    ∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∃ e : E,
      inner ℝ e (spectralFamily β c (online w₀ (fun _ => α) u) T e)
          = inner ℝ e (updateEnergy β (fun _ => α) u T e) ∧
        0 < inner ℝ e (histCov β (online w₀ (fun _ => α) u) T e) := by
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hb : 0 < √β := sqrt_pos.mpr hβ0
  have hb2 : √β ^ 2 = β := sq_sqrt hβ0.le
  set x : ℕ → ℝ := fun t => √β ^ t * (chebS c (t + 1) / √β - chebS c t) with hx
  set K : ℝ := ∑ t ∈ range T, |x t| + 1 with hK
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ t ∈ range T, |x t| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set μ : ℝ := α * G / K with hμ
  have hμpos : 0 < μ := by positivity
  set u : ℕ → E := fun t => if t < T then (μ / α * x t) • e else 0 with hu
  refine ⟨u, ?_, e, ?_⟩
  · intro t
    by_cases ht : t < T
    · simp only [hu, ht, ↓reduceIte]
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos hμpos hα)]
      have h1 : |x t| ≤ ∑ s ∈ range T, |x s| :=
        single_le_sum (f := fun s => |x s|) (fun _ _ => abs_nonneg _) (mem_range.mpr ht)
      have h2 : μ / α = G / K := by rw [hμ]; field_simp
      rw [h2, div_mul_eq_mul_div, div_le_iff₀ hKpos]
      nlinarith
    · simp only [hu, ht, ↓reduceIte, norm_zero]; exact hG.le
  -- the lag profile
  have hlag : ∀ t, t ≤ T → lag β (online w₀ (fun _ => α) u) t = (μ * chebS c t * √β ^ t) • e := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have htT : t < T := by omega
      rw [lag_online_succ, ih (by omega)]
      simp only [hu, htT, ↓reduceIte, smul_smul, ← add_smul]
      congr 1
      simp only [hx]
      have hα0 : α ≠ 0 := hα.ne'
      generalize √β = b at hb hb2 ⊢
      subst hb2
      field_simp
      ring
  have hinner : ∀ t, t ≤ T →
      inner ℝ e (lag β (online w₀ (fun _ => α) u) t) = μ * chebS c t * √β ^ t := by
    intro t ht
    rw [hlag t ht, inner_smul_right, hee, mul_one]
  refine ⟨((directional_energy hβ0 hβ1 w₀ (fun _ => α) u hT c).2.2 hc e).mpr
    ⟨μ * √β ^ T, fun t h1 h2 => ?_⟩, ?_⟩
  · rw [hinner t h2]
    have hr := rpow_half_mul_sqrt_pow hβ0 h2
    have hT' : √β ^ T = √β ^ t * √β ^ (T - t) := by rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [hT']
    calc μ * chebS c t * √β ^ t
        = μ * chebS c t * √β ^ t * (β ^ (((t : ℝ) - T) / 2) * √β ^ (T - t)) := by
          rw [hr, mul_one]
      _ = μ * (√β ^ t * √β ^ (T - t)) * β ^ (((t : ℝ) - T) / 2) * chebS c t := by ring
  · rw [inner_histCov_lag hβ0.ne']
    have hcoef : 0 < (1 - β) / β := div_pos (by linarith) hβ0
    refine mul_pos hcoef ?_
    have h1 : β ^ (T - 1) * inner ℝ e (lag β (online w₀ (fun _ => α) u) 1) ^ 2
        ≤ ∑ t ∈ Icc 1 T, β ^ (T - t) * inner ℝ e (lag β (online w₀ (fun _ => α) u) t) ^ 2 :=
      single_le_sum (f := fun t => β ^ (T - t) * inner ℝ e (lag β (online w₀ (fun _ => α) u) t) ^ 2)
        (fun _ _ => by positivity) (mem_Icc.mpr ⟨le_rfl, hT⟩)
    have h2 : 0 < β ^ (T - 1) * inner ℝ e (lag β (online w₀ (fun _ => α) u) 1) ^ 2 := by
      rw [hinner 1 hT, chebS_one, mul_one, pow_one]
      positivity
    linarith

/-- Optimality of the upper constant in `eq:geometry_spectral`. -/
theorem spectral_upper_optimal [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E)
    {α G : ℝ} (hα : 0 < α) (hG : 0 < G) {T : ℕ} (hT : 1 ≤ T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / T)) (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0) :
    ∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
      histCov β (online w₀ (fun _ => α) u) T ≤ C • updateEnergy β (fun _ => α) u T →
        (1 + β - 2 * √β * cos θ)⁻¹ ≤ C := by
  obtain ⟨u, hu, e, heq, hpos⟩ :=
    spectral_attained hβ0 hβ1 w₀ hα hG hT (Or.inl (cos_pi_div_lt_cos hT hθ.1 hθ.2))
  refine ⟨u, hu, fun C hC => ?_⟩
  rw [spectralFamily_of_ratio _ (ratio_root_minus hT hθ hroot), _root_.smul_apply,
    inner_smul_right] at heq
  rw [loewner_le_iff (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))] at hC
  have h := hC e
  rw [_root_.smul_apply, inner_smul_right, ← heq] at h
  have hk := spec_const_pos hβ0 hβ1 (cos_le_one θ)
  set S := inner ℝ e (histCov β (online w₀ (fun _ => α) u) T e)
  have h1 : 1 ≤ C * (1 + β - 2 * √β * cos θ) :=
    le_of_mul_le_mul_right (by linarith) hpos
  rw [inv_le_iff_one_le_mul₀' hk]
  linarith

/-- Optimality of the lower constant in `eq:geometry_spectral`. -/
theorem spectral_lower_optimal [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E)
    {α G : ℝ} (hα : 0 < α) (hG : 0 < G) {T : ℕ} (hT : 1 ≤ T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / T)) (hroot : sin ((T + 1) * θ) + √β * sin (T * θ) = 0) :
    ∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
      C • updateEnergy β (fun _ => α) u T ≤ histCov β (online w₀ (fun _ => α) u) T →
        C ≤ (1 + β + 2 * √β * cos θ)⁻¹ := by
  obtain ⟨u, hu, e, heq, hpos⟩ :=
    spectral_attained hβ0 hβ1 w₀ hα hG hT
      (Or.inr (neg_lt_neg (cos_pi_div_lt_cos hT hθ.1 hθ.2)))
  refine ⟨u, hu, fun C hC => ?_⟩
  rw [spectralFamily_of_ratio _ (ratio_root_plus hT hθ hroot), _root_.smul_apply,
    inner_smul_right, show 1 + β - 2 * √β * -cos θ = 1 + β + 2 * √β * cos θ by ring] at heq
  rw [loewner_le_iff (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) (isSymm_histCov _ _ _)] at hC
  have h := hC e
  rw [_root_.smul_apply, inner_smul_right, ← heq] at h
  have hk : 0 < 1 + β + 2 * √β * cos θ := by
    have := spec_const_pos hβ0 hβ1 (c := -cos θ) (by linarith [neg_one_le_cos θ]); linarith
  set S := inner ℝ e (histCov β (online w₀ (fun _ => α) u) T e)
  have h1 : C * (1 + β + 2 * √β * cos θ) ≤ 1 :=
    le_of_mul_le_mul_right (by linarith) hpos
  calc C = C * (1 + β + 2 * √β * cos θ) * (1 + β + 2 * √β * cos θ)⁻¹ := by
        field_simp
    _ ≤ 1 * (1 + β + 2 * √β * cos θ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hk.le)
    _ = _ := one_mul _

lemma root_mem_Ioo_zero {T : ℕ} (hT : 1 ≤ T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1))) : θ ∈ Set.Ioo 0 (π / T) :=
  ⟨root_lo_pos.trans hθ.1, hθ.2.trans ((root_mid_lt_hi hT).trans (root_hi_lt_pi_div hT))⟩

lemma root'_mem_Ioo_zero {T : ℕ} (hT : 1 ≤ T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1))) : θ ∈ Set.Ioo 0 (π / T) :=
  ⟨(root_lo_pos.trans (root_lo_lt_mid hT)).trans hθ.1, hθ.2.trans (root_hi_lt_pi_div hT)⟩

/-- `eq:geometry_energy_bounds`. -/
theorem geometry_energy_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    ((1 + √β) ^ 2)⁻¹ • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
      histCov β (online w₀ α u) T ≤ ((1 - √β) ^ 2)⁻¹ • updateEnergy β α u T := by
  have hb0 := sqrt_pos.mpr hβ0
  have hb1 := sqrt_lt_one_of_lt hβ0 hβ1
  obtain ⟨θ, hθ, hroot⟩ := spectral_root_exists hb0 hb1 hT
  obtain ⟨θ', hθ', hroot'⟩ := spectral_root'_exists hb0 hb1 hT
  have hup := geometry_spectral_upper hβ0 hβ1 w₀ α u hT (root_mem_Ioo_zero hT hθ) hroot
  have hlo := geometry_spectral_lower hβ0 hβ1 w₀ α u hT (root'_mem_Ioo_zero hT hθ') hroot'
  have hE := inner_updateEnergy_nonneg hβ0.le hβ1.le α u T
  have hk := spec_const_pos hβ0 hβ1 (cos_le_one θ)
  have hk' : 0 < 1 + β + 2 * √β * cos θ' := by
    have := spec_const_pos hβ0 hβ1 (c := -cos θ') (by linarith [neg_one_le_cos θ']); linarith
  have hsq1 : 0 < (1 - √β) ^ 2 := pow_pos (by linarith) 2
  have hsq2 : 0 < (1 + √β) ^ 2 := by positivity
  have c1 : (1 + β - 2 * √β * cos θ)⁻¹ ≤ ((1 - √β) ^ 2)⁻¹ := by
    apply inv_anti₀ hsq1
    rw [one_sub_sqrt_sq hβ0.le]; nlinarith [cos_le_one θ]
  have c2 : ((1 + √β) ^ 2)⁻¹ ≤ (1 + β + 2 * √β * cos θ')⁻¹ := by
    apply inv_anti₀ hk'
    rw [one_add_sqrt_sq hβ0.le]; nlinarith [cos_le_one θ']
  rw [loewner_le_iff (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))] at hup
  rw [loewner_le_iff (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) (isSymm_histCov _ _ _)] at hlo
  constructor
  · rw [loewner_le_iff (isSymm_smul _ (isSymm_updateEnergy _ _ _ _)) (isSymm_histCov _ _ _)]
    intro v
    have h1 := hlo v
    simp only [_root_.smul_apply, inner_smul_right] at h1 ⊢
    exact le_trans (mul_le_mul_of_nonneg_right c2 (hE v)) h1
  · rw [loewner_le_iff (isSymm_histCov _ _ _) (isSymm_smul _ (isSymm_updateEnergy _ _ _ _))]
    intro v
    have h1 := hup v
    simp only [_root_.smul_apply, inner_smul_right] at h1 ⊢
    exact le_trans h1 (mul_le_mul_of_nonneg_right c1 (hE v))

/-- The uniform constants of `eq:geometry_energy_bounds` are optimal, even for constant
learning rates and bounded updates: no constant valid for all `T ≥ 1` can be smaller (resp.
larger). -/
theorem geometry_energy_bounds_optimal [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (w₀ : E) {α G : ℝ} (hα : 0 < α) (hG : 0 < G) :
    (∀ C : ℝ, (∀ T, 1 ≤ T → ∀ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) →
        histCov β (online w₀ (fun _ => α) u) T ≤ C • updateEnergy β (fun _ => α) u T) →
      ((1 - √β) ^ 2)⁻¹ ≤ C) ∧
    (∀ C : ℝ, (∀ T, 1 ≤ T → ∀ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) →
        C • updateEnergy β (fun _ => α) u T ≤ histCov β (online w₀ (fun _ => α) u) T) →
      C ≤ ((1 + √β) ^ 2)⁻¹) := by
  have hb0 := sqrt_pos.mpr hβ0
  have hb1 := sqrt_lt_one_of_lt hβ0 hβ1
  -- `π / (n + 1) → 0`
  have hlim : Tendsto (fun n : ℕ => π / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat π).comp (tendsto_add_atTop_nat 1)
  have squeeze : ∀ θ : ℕ → ℝ, (∀ n, θ n ∈ Set.Ioo 0 (π / ((n + 1 : ℕ) : ℝ))) →
      Tendsto (fun n => cos (θ n)) atTop (𝓝 1) := by
    intro θ hθ
    have h0 : Tendsto θ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => (hθ n).1.le) (fun n => (hθ n).2.le)
    have := (continuous_cos.tendsto 0).comp h0
    rwa [cos_zero] at this
  constructor
  · intro C hC
    have hex := fun n : ℕ => spectral_root_exists hb0 hb1 (T := n + 1) (by omega)
    choose θ hθ hroot using hex
    have hθ0 : ∀ n, θ n ∈ Set.Ioo 0 (π / ((n + 1 : ℕ) : ℝ)) :=
      fun n => root_mem_Ioo_zero (by omega) (hθ n)
    have hbound : ∀ n, (1 + β - 2 * √β * cos (θ n))⁻¹ ≤ C := by
      intro n
      obtain ⟨u, hu, hopt⟩ :=
        spectral_upper_optimal hβ0 hβ1 w₀ hα hG (T := n + 1) (by omega) (hθ0 n) (hroot n)
      exact hopt C (hC (n + 1) (by omega) u hu)
    have hk : Tendsto (fun n => (1 + β - 2 * √β * cos (θ n))⁻¹) atTop
        (𝓝 (1 + β - 2 * √β * 1)⁻¹) := by
      refine ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (squeeze θ hθ0)))).inv₀ ?_
      have := spec_const_pos hβ0 hβ1 (le_refl (1 : ℝ)); exact this.ne'
    have := le_of_tendsto' hk hbound
    rwa [mul_one, ← one_sub_sqrt_sq hβ0.le] at this
  · intro C hC
    have hex := fun n : ℕ => spectral_root'_exists hb0 hb1 (T := n + 1) (by omega)
    choose θ hθ hroot using hex
    have hθ0 : ∀ n, θ n ∈ Set.Ioo 0 (π / ((n + 1 : ℕ) : ℝ)) :=
      fun n => root'_mem_Ioo_zero (by omega) (hθ n)
    have hbound : ∀ n, C ≤ (1 + β + 2 * √β * cos (θ n))⁻¹ := by
      intro n
      obtain ⟨u, hu, hopt⟩ :=
        spectral_lower_optimal hβ0 hβ1 w₀ hα hG (T := n + 1) (by omega) (hθ0 n) (hroot n)
      exact hopt C (hC (n + 1) (by omega) u hu)
    have hk : Tendsto (fun n => (1 + β + 2 * √β * cos (θ n))⁻¹) atTop
        (𝓝 (1 + β + 2 * √β * 1)⁻¹) := by
      refine ((tendsto_const_nhds.add (tendsto_const_nhds.mul (squeeze θ hθ0)))).inv₀ ?_
      positivity
    have := ge_of_tendsto' hk hbound
    rwa [mul_one, ← one_add_sqrt_sq hβ0.le] at this

/-- **`thm:geometry_energy`** (appendix C). `E` is a nontrivial real inner product space
(paper: `ℝ^d`, `d ≥ 1`), `0 < β < 1`, `T ≥ 1`, `Σ_T = histCov`, `E_T = updateEnergy`,
`⪯` is the Loewner order, histories are `online w₀ α u` with arbitrary real `α_t` and `u_t`.
Clauses:
(1) `θ_T` exists and is unique in `(π/(2T+1), π/(T+1))`;
(2) `θ'_T` exists and is unique in `(π/(T+1), 2π/(2T+1))`;
(3) for these roots, `eq:geometry_spectral` holds for every history, and both constants are
optimal even among histories with constant `α_t = α > 0` and `‖u_t‖ ≤ G` (`G > 0`);
(4) `eq:geometry_energy_bounds` for every history;
(5) the uniform constants are optimal over all `T ≥ 1` (constant `α`, bounded updates). -/
theorem geometry_energy [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ}
    (hT : 1 ≤ T) :
    (∃! θ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) ∧
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0) ∧
    (∃! θ, θ ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) ∧
      sin ((T + 1) * θ) + √β * sin (T * θ) = 0) ∧
    (∀ θ θ' : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      θ' ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) →
      sin ((T + 1) * θ') + √β * sin (T * θ') = 0 →
      (∀ (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E),
        (1 + β + 2 * √β * cos θ')⁻¹ • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
        histCov β (online w₀ α u) T ≤ (1 + β - 2 * √β * cos θ)⁻¹ • updateEnergy β α u T) ∧
      (∀ (w₀ : E) (α G : ℝ), 0 < α → 0 < G →
        (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          histCov β (online w₀ (fun _ => α) u) T ≤ C • updateEnergy β (fun _ => α) u T →
            (1 + β - 2 * √β * cos θ)⁻¹ ≤ C) ∧
        (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          C • updateEnergy β (fun _ => α) u T ≤ histCov β (online w₀ (fun _ => α) u) T →
            C ≤ (1 + β + 2 * √β * cos θ')⁻¹))) ∧
    (∀ (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E),
      ((1 + √β) ^ 2)⁻¹ • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
      histCov β (online w₀ α u) T ≤ ((1 - √β) ^ 2)⁻¹ • updateEnergy β α u T) ∧
    (∀ (w₀ : E) (α G : ℝ), 0 < α → 0 < G →
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) →
          histCov β (online w₀ (fun _ => α) u) T' ≤ C • updateEnergy β (fun _ => α) u T') →
        ((1 - √β) ^ 2)⁻¹ ≤ C) ∧
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) →
          C • updateEnergy β (fun _ => α) u T' ≤ histCov β (online w₀ (fun _ => α) u) T') →
        C ≤ ((1 + √β) ^ 2)⁻¹)) := by
  have hb0 := sqrt_pos.mpr hβ0
  have hb1 := sqrt_lt_one_of_lt hβ0 hβ1
  refine ⟨spectral_root_existsUnique hb0 hb1 hT, spectral_root'_existsUnique hb0 hb1 hT,
    fun θ θ' hθ hr hθ' hr' => ⟨fun w₀ α u => ⟨?_, ?_⟩, fun w₀ α G hα hG => ⟨?_, ?_⟩⟩,
    fun w₀ α u => geometry_energy_bounds hβ0 hβ1 w₀ α u hT,
    fun w₀ α G hα hG => geometry_energy_bounds_optimal hβ0 hβ1 w₀ hα hG⟩
  · exact geometry_spectral_lower hβ0 hβ1 w₀ α u hT (root'_mem_Ioo_zero hT hθ') hr'
  · exact geometry_spectral_upper hβ0 hβ1 w₀ α u hT (root_mem_Ioo_zero hT hθ) hr
  · exact spectral_upper_optimal hβ0 hβ1 w₀ hα hG hT (root_mem_Ioo_zero hT hθ) hr
  · exact spectral_lower_optimal hβ0 hβ1 w₀ hα hG hT (root'_mem_Ioo_zero hT hθ') hr'

end

end EMA
