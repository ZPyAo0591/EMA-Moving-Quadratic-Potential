/-
`prop:optimizer_updates` (appendix A): assembled statement.

Parameters are `p × q` matrices, vectorized as `ℝ^d` with `d = pq` and coordinates indexed by
`Fin p × Fin q` (so `vec`/`mat` are `vecM`/`matV`). Taking `q = 1` gives an arbitrary `d`.
The Euclidean norm is `l2norm` (Mathlib's `EuclideanSpace` norm). All component results are
also available for an arbitrary finite coordinate type (`EMA/Foundations/OptimizerBounds.lean`)
and, for SGD/Momentum, an arbitrary normed space.
-/
import EMA.Foundations.Polar

namespace EMA

open Finset

noncomputable section

/-- Momentum commutes with linear maps. -/
lemma momentum_map {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (β₁ : ℝ) (g : ℕ → E) (t : ℕ) :
    f (momentum β₁ g t) = momentum β₁ (fun s => f (g s)) t := by
  induction t with
  | zero => simp [momentum]
  | succ t ih => rw [momentum_succ, momentum_succ, map_add, map_smul, map_smul, ih]

variable {ι : Type*} [Fintype ι]

/-- `l2norm` of the momentum equals the Euclidean norm of the momentum of the embedded
gradients. -/
lemma l2norm_momentum (β₁ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    l2norm (momentum β₁ g t)
      = ‖momentum β₁ (fun s => (WithLp.toLp 2 (g s) : EuclideanSpace ℝ ι)) t‖ := by
  have := momentum_map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap β₁ g t
  rw [l2norm]
  congr 1

/-- Momentum row in `l2norm` form. -/
theorem momentum_row_l2 {β₁ G : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (g : ℕ → ι → ℝ)
    (hg : ∀ t, l2norm (g t) ≤ G) (t : ℕ) :
    l2norm (momentum β₁ g t) ≤ G * (1 - β₁ ^ (t + 1)) ∧
    ∀ g' : ℕ → ι → ℝ, (∀ s < t, g s = g' s) →
      l2norm (momentum β₁ g t - momentum β₁ g' t) ≤ (1 - β₁) * l2norm (g t - g' t) := by
  refine ⟨?_, fun g' h => ?_⟩
  · rw [l2norm_momentum]
    exact momentum_norm_le hβ0 hβ1.le _ t (fun s _ => hg s)
  · rw [momentum_sub_of_eq β₁ g g' t h, l2norm, WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    rfl

/-- **`prop:optimizer_updates`** (appendix A). Let `p, q ≥ 1`, `d = pq`, `β₁, β₂ ∈ [0,1)`,
`ε > 0`, `G > 0`, and let the stochastic gradients satisfy `‖g_t‖ ≤ G` for all `t`
(`ass:bounded_stochastic_gradients`). Then for every `t`:
* Adam, `eq:optimizer_weight_constant`: `‖u_t‖_∞ ≤ min{G/ε, √(∑_s a_{t,s}²/b_{t,s})}`;
* SGD: `‖g_t‖ ≤ G` and `κ = 1`;
* Momentum: `‖m_t‖ ≤ G(1-β₁^{t+1})` and `κ = 1-β₁` (shared preceding state);
* Adam: `‖u_t‖ ≤ min{G/ε, √(d ∑ a²/b)}` and `κ_t = (a_{t,t} + √b_{t,t} min{G/ε, √(∑ a²/b)})/ε`
  for current gradients of norm `≤ G` with a shared preceding state;
* signSGD: `‖sign(g_t)‖ ≤ √d`, and no finite `κ` works;
* Muon (`vec(pol(mat(m_t)))`, exact polar factor): `‖u_t‖ ≤ √(min{p,q})`, and no finite `κ`
  works (zero preceding state).
Conventions `0/0 = 0`, `a²/0 = +∞`, `0^0 = 1`, `sign 0 = 0` are those of the definitions;
see `ofReal_adamConst`/`ofReal_adamNormConst` for the `+∞` handling. -/
theorem optimizer_updates {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {β₁ β₂ ε G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hG : 0 < G)
    (g : ℕ → Fin p × Fin q → ℝ) (hg : ∀ t, l2norm (g t) ≤ G) (t : ℕ) :
    -- Adam ∞-norm bound
    (∀ j, |adamUpdate β₁ β₂ ε g t j| ≤ adamConst β₁ β₂ G ε t) ∧
    -- SGD
    (l2norm (g t) ≤ G ∧
      ∀ g' : ℕ → Fin p × Fin q → ℝ, l2norm (g t - g' t) ≤ 1 * l2norm (g t - g' t)) ∧
    -- Momentum
    (l2norm (momentum β₁ g t) ≤ G * (1 - β₁ ^ (t + 1)) ∧
      ∀ g' : ℕ → Fin p × Fin q → ℝ, (∀ s < t, g s = g' s) →
        l2norm (momentum β₁ g t - momentum β₁ g' t) ≤ (1 - β₁) * l2norm (g t - g' t)) ∧
    -- Adam
    (l2norm (adamUpdate β₁ β₂ ε g t) ≤ adamNormConst β₁ β₂ G ε (p * q) t ∧
      ∀ g' : ℕ → Fin p × Fin q → ℝ, (∀ s < t, g s = g' s) → l2norm (g' t) ≤ G →
        l2norm (adamUpdate β₁ β₂ ε g t - adamUpdate β₁ β₂ ε g' t)
          ≤ adamKappa β₁ β₂ G ε t * l2norm (g t - g' t)) ∧
    -- signSGD
    (l2norm (signUpdate (g t)) ≤ √((p * q : ℕ) : ℝ) ∧
      ∀ κ : ℝ, ∃ x y : Fin p × Fin q → ℝ, l2norm x ≤ G ∧ l2norm y ≤ G ∧
        κ * l2norm (x - y) < l2norm (signUpdate x - signUpdate y)) ∧
    -- Muon
    (l2norm (muonUpdate β₁ g t) ≤ √(min p q : ℝ) ∧
      ∀ κ : ℝ, ∃ x y : ℕ → Fin p × Fin q → ℝ, (∀ s < t, x s = y s) ∧
        (∀ s, l2norm (x s) ≤ G) ∧ (∀ s, l2norm (y s) ≤ G) ∧
        κ * l2norm (x t - y t) < l2norm (muonUpdate β₁ x t - muonUpdate β₁ y t)) := by
  have : Nonempty (Fin p × Fin q) := ⟨(⟨0, hp⟩, ⟨0, hq⟩)⟩
  have hcard : Fintype.card (Fin p × Fin q) = p * q := by simp
  refine ⟨adam_coord_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t (fun s _ => hg s),
    ⟨hg t, fun g' => by rw [one_mul]⟩,
    momentum_row_l2 hβ₁0 hβ₁1 g hg t, ⟨?_, fun g' hgg hg' =>
      adam_sensitivity hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g g' t hgg (fun s _ => hg s) hg'⟩,
    ⟨?_, fun κ => sign_not_lipschitz hG κ⟩,
    ⟨muon_norm_le β₁ g t, fun κ => muon_not_lipschitz hp hq hβ₁1 hG t κ⟩⟩
  · have := adam_norm_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t (fun s _ => hg s)
    rwa [hcard] at this
  · have := sign_norm_le (g t)
    rwa [hcard] at this

/-- Final remark of the proof: each listed optimizer has a uniform-in-`t` update bound
(`G` for SGD and Momentum, `G/ε` for Adam, `√d` for signSGD, `√(min{p,q})` for Muon), so
`max{G, sup_t G_t}` is finite. -/
theorem optimizer_uniform_bounds {p q : ℕ} {β₁ β₂ ε G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε)
    (g : ℕ → Fin p × Fin q → ℝ) (hg : ∀ t, l2norm (g t) ≤ G) :
    ∃ B : ℝ, G ≤ B ∧ ∀ t, l2norm (g t) ≤ B ∧ l2norm (momentum β₁ g t) ≤ B ∧
      l2norm (adamUpdate β₁ β₂ ε g t) ≤ B ∧ l2norm (signUpdate (g t)) ≤ B ∧
      l2norm (muonUpdate β₁ g t) ≤ B := by
  have hG : 0 ≤ G := (l2norm_nonneg _).trans (hg 0)
  refine ⟨max (max G (G / ε)) (max √((p * q : ℕ) : ℝ) √(min p q : ℝ)), ?_, fun t => ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  have hcard : Fintype.card (Fin p × Fin q) = p * q := by simp
  have hB1 : G ≤ max (max G (G / ε)) (max √((p * q : ℕ) : ℝ) √(min p q : ℝ)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨(hg t).trans hB1, ?_, ?_, ?_, ?_⟩
  · refine ((momentum_row_l2 hβ₁0 hβ₁1 g hg t).1.trans ?_).trans hB1
    have : 0 ≤ β₁ ^ (t + 1) := pow_nonneg hβ₁0 _
    nlinarith
  · have h := adam_norm_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t (fun s _ => hg s)
    refine h.trans ?_
    have : adamNormConst β₁ β₂ G ε (Fintype.card (Fin p × Fin q)) t ≤ G / ε := by
      unfold adamNormConst; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have := sign_norm_le (g t)
    rw [hcard] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (muon_norm_le β₁ g t).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Measurability of the update maps (`ass:update_sensitivity` requires a jointly measurable
update map). The optimizer state at time `t` is a function of the preceding gradients, so the
update is a function of the gradient history `g : ℕ → ι → ℝ`; it is continuous for the product
topology, hence measurable for the product σ-algebra, jointly in state and current gradient. -/

omit [Fintype ι] in
theorem continuous_momentum (β₁ : ℝ) (t : ℕ) :
    Continuous fun g : ℕ → ι → ℝ => momentum β₁ g t := by
  induction t with
  | zero =>
    show Continuous fun g : ℕ → ι → ℝ => (1 - β₁) • g 0
    fun_prop
  | succ t ih =>
    show Continuous fun g : ℕ → ι → ℝ => β₁ • momentum β₁ g t + (1 - β₁) • g (t + 1)
    fun_prop

omit [Fintype ι] in
theorem continuous_secondMoment (β₂ : ℝ) (t : ℕ) :
    Continuous fun g : ℕ → ι → ℝ => secondMoment β₂ g t := by
  induction t with
  | zero =>
    show Continuous fun g : ℕ → ι → ℝ => fun j => (1 - β₂) * g 0 j ^ 2
    fun_prop
  | succ t ih =>
    show Continuous fun g : ℕ → ι → ℝ =>
      fun j => β₂ * secondMoment β₂ g t j + (1 - β₂) * g (t + 1) j ^ 2
    fun_prop

omit [Fintype ι] in
theorem continuous_adamUpdate (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    Continuous fun g : ℕ → ι → ℝ => adamUpdate β₁ β₂ ε g t := by
  refine continuous_pi fun j => ?_
  have hm : Continuous fun g : ℕ → ι → ℝ => momentum β₁ g t j :=
    (continuous_apply j).comp (continuous_momentum β₁ t)
  have hv : Continuous fun g : ℕ → ι → ℝ => secondMoment β₂ g t j :=
    (continuous_apply j).comp (continuous_secondMoment β₂ t)
  show Continuous fun g : ℕ → ι → ℝ => (momentum β₁ g t j / (1 - β₁ ^ (t + 1))) /
    (Real.sqrt (secondMoment β₂ g t j / (1 - β₂ ^ (t + 1))) + ε)
  exact (hm.div_const _).div ((hv.div_const _).sqrt.add continuous_const)
    fun g => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε).ne'

/-- The SGD, Momentum and Adam update maps at time `t` are Borel-measurable functions of the
gradient history (jointly in the preceding state and the current gradient), as required by the
first sentence of `ass:update_sensitivity`. -/
theorem optimizer_maps_measurable (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    Measurable (fun g : ℕ → ι → ℝ => g t) ∧
    Measurable (fun g : ℕ → ι → ℝ => momentum β₁ g t) ∧
    Measurable (fun g : ℕ → ι → ℝ => adamUpdate β₁ β₂ ε g t) :=
  ⟨measurable_pi_apply t, (continuous_momentum β₁ t).measurable,
    (continuous_adamUpdate β₁ β₂ hε t).measurable⟩

/-- The right-hand side of `eq:optimizer_uniform_bound`,
`max{G, √d, min{G/ε, √(d ∑_s a_{t,s}²/b_{t,s})}}`, as a real number (the `+∞` convention of
the inner square root is handled by `adamNormConst`; see `ofReal_optimizerEnvelope`). -/
def optimizerEnvelope (β₁ β₂ G ε : ℝ) (d t : ℕ) : ℝ :=
  max (max G √(d : ℝ)) (adamNormConst β₁ β₂ G ε d t)

/-- `optimizerEnvelope` is exactly `max{G, √d, min{G/ε, (d S)^{1/2}}}` in `ℝ≥0∞`, where
`S = ∑_s a_{t,s}²/b_{t,s}` uses `0/0 = 0`, `a²/0 = +∞` and `√(+∞) = +∞`. -/
theorem ofReal_optimizerEnvelope (β₁ β₂ G ε : ℝ) (d t : ℕ) (hd : d ≠ 0) :
    ENNReal.ofReal (optimizerEnvelope β₁ β₂ G ε d t)
      = max (max (ENNReal.ofReal G) (ENNReal.ofReal √(d : ℝ)))
          (min (ENNReal.ofReal (G / ε)) ((d * adamRatioSum β₁ β₂ t) ^ (1 / 2 : ℝ))) := by
  rw [optimizerEnvelope, ENNReal.ofReal_max, ENNReal.ofReal_max, ofReal_adamNormConst _ _ _ _ _ _ hd]

lemma adamNormConst_le_div {β₁ β₂ G ε : ℝ} (d t : ℕ) : adamNormConst β₁ β₂ G ε d t ≤ G / ε := by
  unfold adamNormConst; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- **`eq:optimizer_uniform_bound`** (`prop:optimizer_updates`). Let `p, q ≥ 1`, `d = pq`,
`β₁, β₂ ∈ [0,1)`, `ε > 0`, `G > 0`, and `‖g_t‖ ≤ G` for all `t`. For every `t` and each of the five
optimizers, `‖u_t‖ ≤ G_t ≤ max{G, √d, min{G/ε, √(d ∑_s a_{t,s}²/b_{t,s})}}`, with `G_t` the table
entry (`G`, `G(1-β₁^{t+1})`, `min{G/ε, √(d∑a²/b)}`, `√d`, `√(min{p,q})`). Moreover (closing remark
of the proof) every `G_t`, and `G`, is at most `max{G, √d, G/ε}`, independently of `t`; hence
`max{G, sup_t G_t} ≤ max{G, √d, G/ε} < ∞`. -/
theorem optimizer_uniform_bound {p q : ℕ} (hq : 0 < q) {β₁ β₂ ε G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hG : 0 < G)
    (g : ℕ → Fin p × Fin q → ℝ) (hg : ∀ t, l2norm (g t) ≤ G) (t : ℕ) :
    -- SGD
    (l2norm (g t) ≤ G ∧ G ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- Momentum
    (l2norm (momentum β₁ g t) ≤ G * (1 - β₁ ^ (t + 1)) ∧
      G * (1 - β₁ ^ (t + 1)) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- Adam
    (l2norm (adamUpdate β₁ β₂ ε g t) ≤ adamNormConst β₁ β₂ G ε (p * q) t ∧
      adamNormConst β₁ β₂ G ε (p * q) t ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- signSGD
    (l2norm (signUpdate (g t)) ≤ √((p * q : ℕ) : ℝ) ∧
      √((p * q : ℕ) : ℝ) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- Muon
    (l2norm (muonUpdate β₁ g t) ≤ √(min p q : ℝ) ∧
      √(min p q : ℝ) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- uniform-in-`t` bound of the closing remark
    (G ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      G * (1 - β₁ ^ (t + 1)) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      adamNormConst β₁ β₂ G ε (p * q) t ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      √((p * q : ℕ) : ℝ) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      √(min p q : ℝ) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε)) := by
  have hcard : Fintype.card (Fin p × Fin q) = p * q := by simp
  have hmom : G * (1 - β₁ ^ (t + 1)) ≤ G := by
    have : 0 ≤ β₁ ^ (t + 1) := pow_nonneg hβ₁0 _
    nlinarith
  have hmin : √(min p q : ℝ) ≤ √((p * q : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    push_cast
    exact (min_le_left _ _).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hq))
  have hGenv : G ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hdenv : √((p * q : ℕ) : ℝ) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hGM : G ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hdM : √((p * q : ℕ) : ℝ) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨⟨hg t, hGenv⟩, ⟨(momentum_row_l2 hβ₁0 hβ₁1 g hg t).1, hmom.trans hGenv⟩,
    ⟨?_, le_max_right _ _⟩, ⟨?_, hdenv⟩, ⟨muon_norm_le β₁ g t, hmin.trans hdenv⟩,
    hGM, hmom.trans hGM, (adamNormConst_le_div _ _).trans (le_max_right _ _), hdM,
    hmin.trans hdM⟩
  · have := adam_norm_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε g t (fun s _ => hg s)
    rwa [hcard] at this
  · have := sign_norm_le (g t)
    rwa [hcard] at this

end

end EMA
