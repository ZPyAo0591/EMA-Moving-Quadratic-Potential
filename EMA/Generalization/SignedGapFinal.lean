/-
`thm:explicit_signed_gap`, final bound `eq:signed_gap_final`.

* `integral_drawCount`, `integral_drawCount_sq` : the number `C = ∑_l I_{l,i}` of the `b` i.i.d.
  uniform draws selecting `i` has mean `b/N` and second moment `(b/N)² + (b/N)(1 - 1/N)`.
* `integral_sched_marginal`, `integral_sched_pair` : under `SchedUniform`, each batch is uniform
  and two different batches are independent.
* `integral_sq_weighted_counts` : `E(∑_{s<t} a_s C_s)² = (b/N)²(∑ a_s)² + (b/N)(1-1/N)∑ a_s²`.
* `psgd_pair_second_moment` : `eq:paired_minibatch_second_moment`,
  `E‖d_{t,i}‖² ≤ 4α²G²[(1-r^t)²/(N²(1-r)²) + (1-1/N)(1-r^{2t})/(b₀N(1-r²))]`.
* `weighted_pair_moment` : `∑_t q_{T,t}(1-r^t)² = 1 - 2ρ_T(r) + ρ_T(r²)`,
  `∑_t q_{T,t}(1-r^{2t}) = 1 - ρ_T(r²)`.
* `signed_gap_final` : `eq:signed_gap_final`.
-/
import EMA.Generalization.SignedGapHistory
import EMA.Generalization.PotentialStability

namespace EMA

open MeasureTheory Finset
open scoped RealInnerProductSpace

noncomputable section

/-! ### Moments of the draw counts -/

section Counts

variable {N b : ℕ}

lemma integral_drawCount [NeZero N] (i : Fin N) :
    ∫ J, drawCount J i ∂unifPi b N = b * (N : ℝ)⁻¹ := by
  unfold drawCount
  rw [integral_finsetSum _ fun l _ => .of_finite]
  rw [sum_congr rfl fun l _ =>
    integral_unifPi_coord l (fun j : Fin N => if j = i then (1 : ℝ) else 0)]
  simp

lemma integral_drawCount_sq [NeZero N] (i : Fin N) :
    ∫ J, drawCount J i ^ 2 ∂unifPi b N
      = (b * (N : ℝ)⁻¹) ^ 2 + b * (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) := by
  have hexp : ∀ J : Fin b → Fin N, drawCount J i ^ 2 = ∑ l, ∑ l',
      (if J l = i then (1 : ℝ) else 0) * (if J l' = i then (1 : ℝ) else 0) := by
    intro J
    rw [drawCount, sq, sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun l _ => .of_finite]
  have hpair : ∀ l l' : Fin b, ∫ J, (if J l = i then (1 : ℝ) else 0)
      * (if J l' = i then (1 : ℝ) else 0) ∂unifPi b N
      = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ + (if l = l' then (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) else 0) := by
    intro l l'
    split_ifs with hll
    · subst hll
      have h1 : ∀ J : Fin b → Fin N, (if J l = i then (1 : ℝ) else 0)
          * (if J l = i then (1 : ℝ) else 0) = if J l = i then (1 : ℝ) else 0 := by
        intro J; by_cases h : J l = i <;> simp [h]
      simp_rw [h1]
      refine (integral_unifPi_coord l (fun j : Fin N => if j = i then (1 : ℝ) else 0)).trans ?_
      simp only [sum_ite_eq', mem_univ, ite_true, mul_one]
      ring
    · rw [integral_unifPi_coord_mul (f := fun j : Fin N => if j = i then (1 : ℝ) else 0)
        (g := fun j : Fin N => if j = i then (1 : ℝ) else 0) hll,
        integral_unifPi_coord l (fun j : Fin N => if j = i then (1 : ℝ) else 0),
        integral_unifPi_coord l' (fun j : Fin N => if j = i then (1 : ℝ) else 0)]
      simp
  rw [sum_congr rfl fun l _ => (integral_finsetSum _ fun l' _ => .of_finite)]
  simp_rw [hpair]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Counts

/-! ### Independence of batches under `SchedUniform` -/

section Sched

variable {Θ : Type*} [MeasurableSpace Θ] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma integral_sched_marginal (Q : Measure Θ) [IsProbabilityMeasure Q] {w₀ : Θ → E}
    (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) (hlaw : SchedUniform Q w₀ sched) (s : ℕ)
    (f : (Fin b → Fin N) → ℝ) :
    ∫ θ, f (sched θ s) ∂Q = ∫ J, f J ∂unifPi b N := by
  have hpre := measurable_schedPrefix hw₀ hsched s
  have hJ : Measurable fun θ => sched θ s := measurable_pi_iff.2 fun l => hsched s l
  have hf : Measurable f := measurable_of_countable f
  have h := integral_map (μ := Q) (φ := fun θ => (schedPrefix w₀ sched s θ, sched θ s))
    (hpre.prodMk hJ).aemeasurable
    (f := fun x : (E × (Fin s → Fin b → Fin N)) × (Fin b → Fin N) => f x.2)
    (hf.comp measurable_snd).aestronglyMeasurable
  simp only at h
  rw [hlaw s, integral_fun_snd] at h
  rw [← h]
  simp

lemma integral_sched_pair (Q : Measure Θ) [IsProbabilityMeasure Q] {w₀ : Θ → E}
    (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) (hlaw : SchedUniform Q w₀ sched)
    {s s' : ℕ} (h : s < s') (f g : (Fin b → Fin N) → ℝ) :
    ∫ θ, f (sched θ s) * g (sched θ s') ∂Q
      = (∫ J, f J ∂unifPi b N) * ∫ J, g J ∂unifPi b N := by
  have hpre := measurable_schedPrefix hw₀ hsched s'
  have hJ : Measurable fun θ => sched θ s' := measurable_pi_iff.2 fun l => hsched s' l
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  have hF : Measurable fun p : E × (Fin s' → Fin b → Fin N) => f (p.2 ⟨s, h⟩) :=
    hf.comp ((measurable_pi_apply _).comp measurable_snd)
  have h1 := integral_map (μ := Q) (φ := fun θ => (schedPrefix w₀ sched s' θ, sched θ s'))
    (hpre.prodMk hJ).aemeasurable
    (f := fun x : (E × (Fin s' → Fin b → Fin N)) × (Fin b → Fin N) => f (x.1.2 ⟨s, h⟩) * g x.2)
    ((hF.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
  simp only at h1
  have h2 := integral_prod_mul (μ := Q.map (schedPrefix w₀ sched s')) (ν := unifPi b N)
    (fun p : E × (Fin s' → Fin b → Fin N) => f (p.2 ⟨s, h⟩)) g
  have h3 := integral_map (μ := Q) (φ := schedPrefix w₀ sched s') hpre.aemeasurable
    (f := fun p : E × (Fin s' → Fin b → Fin N) => f (p.2 ⟨s, h⟩)) hF.aestronglyMeasurable
  rw [hlaw s', h2, h3] at h1
  rw [show (∫ θ, f (sched θ s) * g (sched θ s') ∂Q)
    = ∫ x, f ((schedPrefix w₀ sched s' x).2 ⟨s, h⟩) * g (sched x s') ∂Q from rfl, ← h1]
  congr 1
  exact integral_sched_marginal Q hw₀ hsched hlaw s f

/-- `E(∑_{s<t} a_s C_s)² = (b/N)²(∑ a_s)² + (b/N)(1-1/N)∑ a_s²` with `C_s = ∑_l I_{s,l,i}`. -/
theorem integral_sq_weighted_counts [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {w₀ : Θ → E} (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) (hlaw : SchedUniform Q w₀ sched)
    (a : ℕ → ℝ) (i : Fin N) (t : ℕ) :
    ∫ θ, (∑ s ∈ range t, a s * drawCount (sched θ s) i) ^ 2 ∂Q
      = (b * (N : ℝ)⁻¹) ^ 2 * (∑ s ∈ range t, a s) ^ 2
        + b * (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) * ∑ s ∈ range t, a s ^ 2 := by
  have hCm : ∀ s, Measurable fun θ => drawCount (sched θ s) i := fun s =>
    (measurable_of_countable (fun J : Fin b → Fin N => drawCount J i)).comp
      (measurable_pi_iff.2 fun l => hsched s l)
  have hCb : ∀ s θ, |drawCount (sched θ s) i| ≤ b := fun s θ => by
    rw [abs_of_nonneg (drawCount_nonneg _ _)]; exact drawCount_le _ _
  have hint : ∀ s s', Integrable (fun θ => a s * a s'
      * (drawCount (sched θ s) i * drawCount (sched θ s') i)) Q := fun s s' =>
    (Integrable.of_bound ((hCm s).mul (hCm s')).aestronglyMeasurable ((b : ℝ) * b)
      (ae_of_all _ fun θ => by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCb s θ) (hCb s' θ) (abs_nonneg _) (Nat.cast_nonneg _))).const_mul _
  have hpair : ∀ s s', ∫ θ, drawCount (sched θ s) i * drawCount (sched θ s') i ∂Q
      = (b * (N : ℝ)⁻¹) ^ 2 + (if s = s' then b * (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) else 0) := by
    intro s s'
    rcases lt_trichotomy s s' with h | h | h
    · rw [if_neg h.ne, add_zero, integral_sched_pair Q hw₀ hsched hlaw h
        (fun J => drawCount J i) (fun J => drawCount J i), integral_drawCount, sq]
    · subst h
      rw [if_pos rfl]
      simp_rw [← sq]
      rw [integral_sched_marginal Q hw₀ hsched hlaw s (fun J => drawCount J i ^ 2),
        integral_drawCount_sq]
    · rw [if_neg h.ne', add_zero]
      simp_rw [mul_comm (drawCount (sched _ s) i)]
      rw [integral_sched_pair Q hw₀ hsched hlaw h (fun J => drawCount J i)
        (fun J => drawCount J i), integral_drawCount, sq]
  have hexp : (fun θ => (∑ s ∈ range t, a s * drawCount (sched θ s) i) ^ 2)
      = fun θ => ∑ s ∈ range t, ∑ s' ∈ range t,
          a s * a s' * (drawCount (sched θ s) i * drawCount (sched θ s') i) := by
    funext θ
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  rw [hexp, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => hint s s']
  simp_rw [integral_finsetSum _ fun s' _ => hint _ s', integral_const_mul]
  simp_rw [hpair, mul_add, sum_add_distrib]
  rw [sq (∑ s ∈ range t, a s), sum_mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s' _ => by ring
  · rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, hs, ite_true]
    ring

end Sched

/-! ### Paired second moment and weighted sums -/

section Pair

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace 𝒵] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Pathwise retained response `‖d_{t,i}‖ ≤ ∑_{s<t} (2αG/b) r^{t-1-s} ∑_l I_{s,l,i}`
(`eq:scalar_response` applied to `eq:minibatch_pair_recursion`). -/
lemma psgd_pair_diff_le {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G L lam α : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLip : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    {w₀ : E} (hw₀ : w₀ ∈ W) (J : ℕ → Fin b → Fin N) (S Z' : Fin N → 𝒵) (i : Fin N) (t : ℕ) :
    ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i (Z' i)) t‖
      ≤ ∑ s ∈ range t, 2 * α * G / b * (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ (t - 1 - s)
          * drawCount (J s) i := by
  have h := scalar_response
    (fun t => ‖psgd W grad α w₀ J S t - psgd W grad α w₀ J (Function.update S i (Z' i)) t‖)
    (fun s => 2 * α * G / b * drawCount (J s) i) (fun _ => √(1 - 2 * α * lam + α ^ 2 * L ^ 2))
    (fun _ => Real.sqrt_nonneg _) (by simp [psgd])
    (fun s => psgd_pair_recursion hne hcl hcv hb hα hG hLip hmono hw₀ J S i (Z' i) s) t
  refine h.trans (le_of_eq (sum_congr rfl fun s _ => ?_))
  rw [prod_const, Nat.card_Ioo, Nat.sub_right_comm]
  ring

/-- `eq:paired_minibatch_second_moment`:
`E‖d_{t,i}‖² ≤ 4α²G²[(1-r^t)²/(N²(1-r)²) + (1-1/N)(1-r^{2t})/(b₀N(1-r²))]`. -/
theorem psgd_pair_second_moment [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α D : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (hlaw : SchedUniform Q w₀ sched) (i : Fin N) (t : ℕ) :
    ∫ ω, ‖psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t
        - psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t‖ ^ 2 ∂(coupled Q P N)
      ≤ 4 * α ^ 2 * G ^ 2 * ((1 - (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ t) ^ 2
          / (N ^ 2 * (1 - √(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2)
        + (1 - 1 / (N : ℝ)) * (1 - (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ (2 * t))
          / (b * N * (1 - (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2))) := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hr1 : r < 1 := sqrt_contraction_lt_one hlam hlamL hα hαL
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set a : ℕ → ℝ := fun s => 2 * α * G / b * r ^ (t - 1 - s) with ha
  set F : Θ → ℝ := fun θ => (∑ s ∈ range t, a s * drawCount (sched θ s) i) ^ 2 with hF
  have hmt : ∀ t, Measurable fun p : Θ × (Fin N → 𝒵) =>
      psgd W grad α (w₀ p.1) (sched p.1) p.2 t := measurable_psgd hne hcl hcv hgradm α hw₀m hsched
  have hrep : Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) => (ω.1, replaced i ω) :=
    measurable_fst.prodMk (measurable_update'.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have hdm : Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ‖psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t
        - psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t‖ ^ 2 :=
    (((hmt t).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      ((hmt t).comp hrep)).norm.pow_const 2
  have hCm : ∀ s, Measurable fun θ => drawCount (sched θ s) i := fun s =>
    (measurable_of_countable (fun J : Fin b → Fin N => drawCount J i)).comp
      (measurable_pi_iff.2 fun l => hsched s l)
  have hFm : Measurable F :=
    (Finset.measurable_sum _ fun s _ => (hCm s).const_mul (a s)).pow_const 2
  have hFb : ∀ θ, ‖F θ‖ ≤ (∑ s ∈ range t, |a s| * b) ^ 2 := by
    intro θ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show (∑ s ∈ range t, a s * drawCount (sched θ s) i) ^ 2 ≤ _
    rw [← sq_abs (∑ s ∈ range t, a s * drawCount (sched θ s) i)]
    refine pow_le_pow_left₀ (abs_nonneg (∑ s ∈ range t, a s * drawCount (sched θ s) i))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)) 2
    rw [abs_mul, abs_of_nonneg (drawCount_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (drawCount_le _ _) (abs_nonneg _)
  have hFint : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) => F ω.1) (coupled Q P N) :=
    Integrable.of_bound (hFm.comp measurable_fst).aestronglyMeasurable _
      (ae_of_all _ fun ω => hFb ω.1)
  have hdint : Integrable (fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      ‖psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t
        - psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t‖ ^ 2) (coupled Q P N) :=
    Integrable.of_bound hdm.aestronglyMeasurable (D ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD _ (psgd_mem hne hcl hcv (hw₀ ω.1) _ _ t) _
        (psgd_mem hne hcl hcv (hw₀ ω.1) _ _ t)) 2)
  have hpt : ∀ ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)),
      ‖psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t
        - psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t‖ ^ 2 ≤ F ω.1 := by
    intro ω
    exact pow_le_pow_left₀ (norm_nonneg _) (psgd_pair_diff_le hne hcl hcv hb hα.le hG hLipg hmono
      (hw₀ ω.1) (sched ω.1) ω.2.1 ω.2.2 i t) 2
  refine (integral_mono hdint hFint hpt).trans (le_of_eq ?_)
  rw [integral_fun_fst (fun θ => F θ)]
  simp only [probReal_univ, one_smul, hF]
  rw [integral_sq_weighted_counts Q hw₀m hsched hlaw a i t]
  -- geometric sums
  have hsum1 : ∑ s ∈ range t, a s = 2 * α * G / b * ((1 - r ^ t) / (1 - r)) := by
    rw [ha, ← mul_sum, sum_range_reflect (fun k => r ^ k) t, geom_sum_eq hr1.ne]
    congr 1
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hsum2 : ∑ s ∈ range t, a s ^ 2 = (2 * α * G / b) ^ 2 * ((1 - r ^ (2 * t)) / (1 - r ^ 2)) := by
    have e : ∀ s, a s ^ 2 = (2 * α * G / b) ^ 2 * (r ^ 2) ^ (t - 1 - s) := fun s => by
      rw [ha, mul_pow, ← pow_mul, ← pow_mul, mul_comm (t - 1 - s) 2]
    simp_rw [e]
    rw [← mul_sum, sum_range_reflect (fun k => (r ^ 2) ^ k) t, geom_sum_eq hr2.ne, ← pow_mul]
    congr 1
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hsum1, hsum2]
  have h1r : (1 - r) ≠ 0 := by linarith
  have h1r2 : (1 - r ^ 2) ≠ 0 := by linarith
  field_simp
  ring

/-- `∑_t q_{T,t}[(1-r^t)²/(N²(1-r)²) + (1-1/N)(1-r^{2t})/(b₀N(1-r²))]
= (1 - 2ρ_T(r) + ρ_T(r²))/(N²(1-r)²) + (1-1/N)(1-ρ_T(r²))/(b₀N(1-r²))`. -/
lemma weighted_pair_moment (β r : ℝ) (T : ℕ) (A B : ℝ) :
    ∑ t ∈ range (T + 1), weight β T t * (A * (1 - r ^ t) ^ 2 + B * (1 - r ^ (2 * t)))
      = A * (1 - 2 * rhoT β r T + rhoT β (r ^ 2) T) + B * (1 - rhoT β (r ^ 2) T) := by
  have hw := weight_sum β T
  simp only [rhoT]
  have e : ∀ t, weight β T t * (A * (1 - r ^ t) ^ 2 + B * (1 - r ^ (2 * t)))
      = (A + B) * weight β T t - 2 * A * (weight β T t * r ^ t)
        + (A - B) * (weight β T t * (r ^ 2) ^ t) := fun t => by
    rw [← pow_mul, mul_comm 2 t, pow_mul]; ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hw]
  ring

end Pair

/-! ### `eq:signed_gap_final` -/

section Final

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma sqrt_min_scaled {k a c : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    √(min (k * a ^ 2) (k * c ^ 2)) ≤ √k * min a c := by
  rcases le_total a c with h | h
  · rw [min_eq_left h]
    calc √(min (k * a ^ 2) (k * c ^ 2)) ≤ √(k * a ^ 2) := Real.sqrt_le_sqrt (min_le_left _ _)
      _ = √k * a := by rw [Real.sqrt_mul hk, Real.sqrt_sq ha]
  · rw [min_eq_right h]
    calc √(min (k * a ^ 2) (k * c ^ 2)) ≤ √(k * c ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = √k * c := by rw [Real.sqrt_mul hk, Real.sqrt_sq hc]

omit [CompleteSpace E] in
lemma measurable_histMin {Ω : Type*} [MeasurableSpace Ω] {β : ℝ} {f : Ω → ℕ → E}
    (hf : ∀ t, Measurable fun ω => f ω t) (T : ℕ) :
    Measurable fun ω => histMin β (f ω) T := by
  have hema : Measurable fun ω => ema β (f ω) T := by
    simp_rw [ema_eq_weighted]
    exact Finset.measurable_sum _ fun t _ => (hf t).const_smul _
  simp_rw [histMin_eq]
  exact (Finset.measurable_sum _ fun t _ => (((hf t).sub hema).norm.pow_const 2).const_mul _)
    |>.const_mul _

/-- **`thm:explicit_signed_gap`, `eq:signed_gap_final`**:
`|γ̃_T - ∑_t q_{T,t} γ_t| ≤ 2LαG√β · min{D((1-β^{2T})/(1+β))^{1/2},
  α(U√((1-β^T)(1+β^{T+1}) - 2T(1-β)β^T)/(1-β) + ((1-β^T)(1-β^{T+1})/(1-β²) min{G², σ²/b₀})^{1/2})}
  · [(1 - 2ρ_T(r) + ρ_T(r²))/(N²(1-r)²) + (1-1/N)(1-ρ_T(r²))/(b₀N(1-r²))]^{1/2}`,
`r = (1 - 2αλ + α²L²)^{1/2}`.

Hypotheses: the projected minibatch SGD conditions of `thm:explicit_sample_memory` (closed
convex nonempty `W`; data-independent initialization `w₀ θ ∈ W`; `α > 0`; batch size `b₀ ≥ 1`;
independent uniform sampling with replacement, `SchedUniform`; `‖∇ℓ‖ ≤ G`, `L`-Lipschitz and
`λ`-strongly monotone on `W`, `0 < λ ≤ L`, `0 < α ≤ λ/L²`; `0 ≤ ℓ ≤ B` on `W`; `∇ℓ(·;z)` is the
gradient of `ℓ(·;z)` within `W`; measurability), the diameter `D` of `W`, the conditional
variance `σ²` of an individual sample gradient under uniform sampling from the dataset in both
histories (`N⁻¹ ∑_k ‖∇ℓ(w_t; S_k) - ∇𝓛_S(w_t)‖² ≤ σ²` a.s., the same for `S_i`), `U` bounding
the `L²` norm of the conditional mean update in both histories, `0 < β < 1`, `N ≥ 1`. -/
theorem signed_gap_final [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β D σ U : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (hlaw : SchedUniform Q w₀ sched)
    (hσ : ∀ t, ∀ᵐ ω ∂(coupled Q P N), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t) (ω.2.1 k)
        - empGrad grad ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)‖ ^ 2 ≤ σ ^ 2)
    (hσi : ∀ (i : Fin N) t, ∀ᵐ ω ∂(coupled Q P N), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t) (replaced i ω k)
        - empGrad grad (replaced i ω) (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t)‖ ^ 2
          ≤ σ ^ 2)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hderiv : ∀ z, ∀ x ∈ W, HasFDerivWithinAt (fun w => ℓ w z) (innerSL ℝ (grad x z)) W x)
    (hU : ∀ t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched (fun d => d.1) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (hUi : ∀ (i : Fin N) t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched
        (fun d => Function.update d.1 i (d.2 i)) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (T : ℕ) :
    |∫ ω, (popRisk P ℓ (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)
        - empRisk ℓ ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)) ∂(coupled Q P N)|
      ≤ 2 * L * α * G * √β
          * min (D * √((1 - β ^ (2 * T)) / (1 + β)))
              (α * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) / (1 - β)
                + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (σ ^ 2 / b))))
          * √((1 - 2 * rhoT β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) T
                + rhoT β ((√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2) T)
              / (N ^ 2 * (1 - √(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2)
            + (1 - 1 / (N : ℝ)) * (1 - rhoT β ((√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2) T)
              / (b * N * (1 - (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2))) := by
  set r := √(1 - 2 * α * lam + α ^ 2 * L ^ 2) with hr
  set traj : Θ → (Fin N → 𝒵) → ℕ → E := fun θ S => psgd W grad α (w₀ θ) (sched θ) S with htraj
  set ν := coupled Q P N with hν
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hr1 : r < 1 := sqrt_contraction_lt_one hlam hlamL hα hαL
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hL : 0 ≤ L := hlam.le.trans hlamL
  have hD0 : 0 ≤ D := by obtain ⟨x, hx⟩ := hne; simpa using hD x hx x hx
  have hG0 : 0 ≤ G := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨z⟩ : Nonempty 𝒵 := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    exact (norm_nonneg _).trans (hG z w hw)
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU 0)
  have hq : ∀ t, 0 ≤ weight β T t := weight_nonneg hβ0.le hβ1.le T
  have hmemW : ∀ θ S t, traj θ S t ∈ W := fun θ S t => psgd_mem hne hcl hcv (hw₀ θ) _ S t
  have hK : ∀ θ S, ema β (traj θ S) T ∈ W := fun θ S =>
    ema_mem_of_convex hβ0.le hβ1.le hcv fun t _ => hmemW θ S t
  have hmt : ∀ t, Measurable fun p : Θ × (Fin N → 𝒵) => traj p.1 p.2 t :=
    measurable_psgd hne hcl hcv hgradm α hw₀m hsched
  have hmT : Measurable fun p : Θ × (Fin N → 𝒵) => ema β (traj p.1 p.2) T := by
    simp_rw [ema_eq_weighted]
    exact Finset.measurable_sum _ fun t _ => (hmt t).const_smul _
  have hbd : ∀ z, ∀ w ∈ W, ‖ℓ w z‖ ≤ B := fun z w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓB z w hw).1]; exact (hℓB z w hw).2
  have hgen : ∀ {f : Θ × (Fin N → 𝒵) → E}, Measurable f → (∀ p, f p ∈ W) →
      Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (f p.1) p.2)
        ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P) ∧
      ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (f p) (p.2 i))
        (Q.prod (Measure.pi fun _ : Fin N => P)) := fun {f} hf hfW =>
    ⟨Integrable.of_bound (hℓm.comp ((hf.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hbd _ _ (hfW _)),
     fun i => Integrable.of_bound (hℓm.comp (hf.prodMk ((measurable_pi_apply i).comp
      measurable_snd))).aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hbd _ _ (hfW _))⟩
  have hFe := hgen hmT fun p => hK p.1 p.2
  have hFt := fun t => hgen (hmt t) fun p => hmemW p.1 p.2 t
  have hrep : ∀ i : Fin N, Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) =>
      (ω.1, replaced i ω) := fun i =>
    measurable_fst.prodMk (measurable_update'.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have hfst : Measurable fun ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) => (ω.1, ω.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  -- the random quantities
  set c : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ := fun ω => histMin β (traj ω.1 ω.2.1) T with hc
  set ci : Fin N → Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ := fun i ω =>
    histMin β (traj ω.1 (replaced i ω)) T with hci
  set Y : Fin N → Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ := fun i ω =>
    ∑ t ∈ range (T + 1), weight β T t * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2
    with hY
  set Hd := β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)) with hHd
  have hcm : Measurable c := measurable_histMin (fun t => (hmt t).comp hfst) T
  have hcim : ∀ i, Measurable (ci i) := fun i => measurable_histMin (fun t => (hmt t).comp (hrep i)) T
  have hYm : ∀ i, Measurable (Y i) := fun i => Finset.measurable_sum _ fun t _ =>
    ((((hmt t).comp hfst).sub ((hmt t).comp (hrep i))).norm.pow_const 2).const_mul _
  have hc0 : ∀ ω, 0 ≤ c ω := fun ω => histMin_nonneg hβ0.le hβ1.le _ T
  have hci0 : ∀ i ω, 0 ≤ ci i ω := fun i ω => histMin_nonneg hβ0.le hβ1.le _ T
  have hY0 : ∀ i ω, 0 ≤ Y i ω := fun i ω => sum_nonneg fun t _ => mul_nonneg (hq t) (sq_nonneg _)
  have hcb : ∀ ω, c ω ≤ Hd := fun ω => histMin_le_domain hβ0.le hβ1.le _ T fun i _ j _ =>
    hD _ (hmemW _ _ i) _ (hmemW _ _ j)
  have hcib : ∀ i ω, ci i ω ≤ Hd := fun i ω => histMin_le_domain hβ0.le hβ1.le _ T fun i _ j _ =>
    hD _ (hmemW _ _ i) _ (hmemW _ _ j)
  have hYb : ∀ i ω, Y i ω ≤ D ^ 2 := by
    intro i ω
    calc Y i ω ≤ ∑ t ∈ range (T + 1), weight β T t * D ^ 2 :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (hD _ (hmemW _ _ t) _ (hmemW _ _ t)) 2) (hq t)
      _ = D ^ 2 := by rw [← sum_mul, weight_sum, one_mul]
  -- `L²` memberships
  have hsqrtL : ∀ {f : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) →
      ∀ K, (∀ ω, f ω ≤ K) → MemLp (fun ω => √(f ω)) 2 ν := fun {f} hf _ K hK =>
    MemLp.of_bound hf.sqrt.aestronglyMeasurable (√K) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hK ω))
  have hcL := hsqrtL hcm hc0 Hd hcb
  have hciL := fun i => hsqrtL (hcim i) (hci0 i) Hd (hcib i)
  have hYL := fun i => hsqrtL (hYm i) (hY0 i) (D ^ 2) (hYb i)
  have hsq_int : ∀ {f : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ}, (∀ ω, 0 ≤ f ω) →
      ∫ ω, ‖√(f ω)‖ ^ 2 ∂ν = ∫ ω, f ω ∂ν := fun {f} hf0 =>
    integral_congr_ae (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hf0 ω)])
  have hcs : ∀ {f g : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)) → ℝ}, (∀ ω, 0 ≤ f ω) → (∀ ω, 0 ≤ g ω) →
      MemLp (fun ω => √(f ω)) 2 ν → MemLp (fun ω => √(g ω)) 2 ν →
      ∫ ω, √(f ω) * √(g ω) ∂ν ≤ √(∫ ω, f ω ∂ν) * √(∫ ω, g ω ∂ν) := by
    intro f g hf0 hg0 hf hg
    have h := integral_inner_le_sqrt hf hg (μ := ν)
    rw [hsq_int hf0, hsq_int hg0] at h
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [RCLike.inner_apply, mul_comm]
  -- `eq:generalization_memory`
  have hsub : ∀ ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)), ∀ i,
      pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T ⊆ W := fun ω i =>
    convexHull_min (Set.union_subset (Set.image_subset_iff.2 fun t _ => hmemW _ _ t)
      (Set.image_subset_iff.2 fun t _ => hmemW _ _ t)) hcv
  have hR : ∀ i : Fin N, Integrable (fun ω =>
      (√(histMin β (traj ω.1 ω.2.1) T) + √(histMin β (traj ω.1 (replaced i ω)) T))
        * √(∑ t ∈ range (T + 1), weight β T t
            * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2)) ν := fun i =>
    ((hcL.add (hciL i)).integrable_mul (hYL i) : _)
  have hmain := generalization_memory Q P hβ0 hβ1 traj ℓ (fun z x => innerSL ℝ (grad x z)) T hL
    (fun ω i z x hx => (hderiv z x (hsub ω i hx)).mono (hsub ω i))
    (fun ω i z x hx y hy => by
      rw [← map_sub, innerSL_apply_norm]; exact hLipg z x (hsub ω i hx) y (hsub ω i hy))
    hFe.1 hFe.2 (fun t _ => (hFt t).1) (fun t _ => (hFt t).2) hR
  refine hmain.trans ?_
  -- the history bound the historical-potential bound in the proof of D.8
  set F1 := (1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T with hF1
  set F2 := (1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) with hF2
  set X := U * √F1 / (1 - β) + √(F2 * min (G ^ 2) (σ ^ 2 / b)) with hX
  set m := min (D * √((1 - β ^ (2 * T)) / (1 + β))) (α * X) with hm
  have hX0 : 0 ≤ X := add_nonneg (div_nonneg (mul_nonneg hU0 (Real.sqrt_nonneg _))
    (by linarith)) (Real.sqrt_nonneg _)
  have hHist := fun i => signed_gap_history Q P hne hcl hcv grad hgradm hb hα hβ0 hβ1 hG hD w₀
    hw₀m hw₀ sched hsched hlaw hσ hσi hU hUi T i
  have hbound : √(min Hd (α ^ 2 * β / 2 * X ^ 2)) ≤ √(β / 2) * m := by
    have e1 : Hd = β / 2 * (D * √((1 - β ^ (2 * T)) / (1 + β))) ^ 2 := by
      have hpos : 0 ≤ (1 - β ^ (2 * T)) / (1 + β) :=
        div_nonneg (sub_nonneg.2 (pow_le_one₀ hβ0.le hβ1.le)) (by linarith)
      rw [mul_pow, Real.sq_sqrt hpos, hHd]
      field_simp
    have e2 : α ^ 2 * β / 2 * X ^ 2 = β / 2 * (α * X) ^ 2 := by ring
    rw [e1, e2]
    exact sqrt_min_scaled (by positivity) (mul_nonneg hD0 (Real.sqrt_nonneg _))
      (mul_nonneg hα.le hX0)
  have hsc : √(∫ ω, c ω ∂ν) ≤ √(β / 2) * m :=
    (Real.sqrt_le_sqrt ((le_max_left _ _).trans (hHist 0 |>.trans (le_of_eq rfl)))).trans hbound
  have hsci : ∀ i, √(∫ ω, ci i ω ∂ν) ≤ √(β / 2) * m := fun i =>
    (Real.sqrt_le_sqrt ((le_max_right _ _).trans (hHist i))).trans hbound
  -- the paired second moments
  set Bk := (1 - 2 * rhoT β r T + rhoT β (r ^ 2) T) / (N ^ 2 * (1 - r) ^ 2)
    + (1 - 1 / (N : ℝ)) * (1 - rhoT β (r ^ 2) T) / (b * N * (1 - r ^ 2)) with hBk
  have hY : ∀ i, √(∫ ω, Y i ω ∂ν) ≤ 2 * α * G * √Bk := by
    intro i
    have hdi : ∀ t, Integrable (fun ω => ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2) ν :=
      fun t => Integrable.of_bound ((((hmt t).comp hfst).sub ((hmt t).comp (hrep i))).norm.pow_const
        2).aestronglyMeasurable (D ^ 2) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hD _ (hmemW _ _ t) _ (hmemW _ _ t)) 2)
    have hEY : ∫ ω, Y i ω ∂ν ≤ 4 * α ^ 2 * G ^ 2 * Bk := by
      simp only [hY]
      rw [integral_finsetSum _ fun t _ => (hdi t).const_mul _]
      simp_rw [integral_const_mul]
      have h2 : ∀ t ∈ range (T + 1), weight β T t * ∫ ω, ‖traj ω.1 ω.2.1 t
          - traj ω.1 (replaced i ω) t‖ ^ 2 ∂ν
          ≤ weight β T t * (4 * α ^ 2 * G ^ 2 * ((1 / (N ^ 2 * (1 - r) ^ 2)) * (1 - r ^ t) ^ 2
            + ((1 - 1 / (N : ℝ)) / (b * N * (1 - r ^ 2))) * (1 - r ^ (2 * t)))) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ((psgd_pair_second_moment Q P hne hcl hcv grad hgradm hb
          hlam hlamL hα hαL hG hLipg hmono hD w₀ hw₀m hw₀ sched hsched hlaw i t).trans
            (le_of_eq ?_)) (hq t)
        ring
      refine (sum_le_sum h2).trans (le_of_eq ?_)
      have := weighted_pair_moment β r T (1 / (N ^ 2 * (1 - r) ^ 2))
        ((1 - 1 / (N : ℝ)) / (b * N * (1 - r ^ 2)))
      rw [show ∑ t ∈ range (T + 1), weight β T t * (4 * α ^ 2 * G ^ 2
          * ((1 / (N ^ 2 * (1 - r) ^ 2)) * (1 - r ^ t) ^ 2
            + ((1 - 1 / (N : ℝ)) / (b * N * (1 - r ^ 2))) * (1 - r ^ (2 * t))))
          = 4 * α ^ 2 * G ^ 2 * ∑ t ∈ range (T + 1), weight β T t
            * ((1 / (N ^ 2 * (1 - r) ^ 2)) * (1 - r ^ t) ^ 2
              + ((1 - 1 / (N : ℝ)) / (b * N * (1 - r ^ 2))) * (1 - r ^ (2 * t))) by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring, this, hBk]
      ring
    calc √(∫ ω, Y i ω ∂ν) ≤ √(4 * α ^ 2 * G ^ 2 * Bk) := Real.sqrt_le_sqrt hEY
      _ = 2 * α * G * √Bk := by
          rw [show 4 * α ^ 2 * G ^ 2 * Bk = (2 * α * G) ^ 2 * Bk by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  -- Cauchy–Schwarz and assembly
  have hterm : ∀ i : Fin N, ∫ ω, (√(c ω) + √(ci i ω)) * √(Y i ω) ∂ν
      ≤ (2 * (√(β / 2) * m)) * (2 * α * G * √Bk) := by
    intro i
    have hsplit : ∫ ω, (√(c ω) + √(ci i ω)) * √(Y i ω) ∂ν
        = ∫ ω, √(c ω) * √(Y i ω) ∂ν + ∫ ω, √(ci i ω) * √(Y i ω) ∂ν := by
      simp_rw [add_mul]
      exact integral_add (hcL.integrable_mul (hYL i)) ((hciL i).integrable_mul (hYL i))
    rw [hsplit]
    have h1 := hcs hc0 (hY0 i) hcL (hYL i)
    have h2 := hcs (hci0 i) (hY0 i) (hciL i) (hYL i)
    have hYs := hY i
    have hm0 : 0 ≤ √(β / 2) * m := by
      exact (Real.sqrt_nonneg _).trans hsc
    calc _ ≤ √(∫ ω, c ω ∂ν) * √(∫ ω, Y i ω ∂ν) + √(∫ ω, ci i ω ∂ν) * √(∫ ω, Y i ω ∂ν) :=
          add_le_add h1 h2
      _ ≤ (√(β / 2) * m) * (2 * α * G * √Bk) + (√(β / 2) * m) * (2 * α * G * √Bk) :=
          add_le_add (mul_le_mul hsc hYs (Real.sqrt_nonneg _) hm0)
            (mul_le_mul (hsci i) hYs (Real.sqrt_nonneg _) hm0)
      _ = _ := by ring
  calc L / (√2 * N) * ∑ i, ∫ ω, (√(histMin β (traj ω.1 ω.2.1) T)
          + √(histMin β (traj ω.1 (replaced i ω)) T)) * √(∑ t ∈ range (T + 1), weight β T t
            * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2) ∂ν
      ≤ L / (√2 * N) * ∑ _i : Fin N, (2 * (√(β / 2) * m)) * (2 * α * G * √Bk) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (by positivity)
    _ = 2 * L * α * G * √β * m * √Bk := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_div' β (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h2' : √(2 : ℝ) ≠ 0 := by positivity
        field_simp
        rw [h2]

end Final

end

end EMA
