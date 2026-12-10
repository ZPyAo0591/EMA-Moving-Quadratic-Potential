/-
`lem:reshuffle_memory` (appendix E, "Exposure concentration under random reshuffling").

Epochs `j : Fin n`, indices `Fin N` (`N ≥ 1`), deterministic weights `a j l` (paper `a_{j,l}`,
zero-padded in the last epoch), independent uniform permutations `σ_j ∈ Perm (Fin N)`.
The permutation matrix `P_j` acts by `(P_j a)_k = a_{σ_j(k)}`; since `σ ↦ σ⁻¹` preserves the uniform
law, this is the same random matrix as the other convention `(P_j a)_k = a_{σ_j⁻¹(k)}`.
`x = ∑_j P_j a_j ∈ ℝ^N` (`EuclideanSpace ℝ (Fin N)`), centered deviation
`‖x - (∑_{j,l} a_{j,l}/N) 𝟙‖`, and `V = ∑_j (∑_l a_{j,l}² - (∑_l a_{j,l})²/N)`.

`Perm (Fin N)` carries the discrete σ-algebra (it is finite); `unifPerm N` is its uniform law.

* `integral_unifPerm_apply` : `E f(σ k) = N⁻¹ ∑_l f l` for uniform `σ`.
* `reshuffle_second_moment` : `eq:reshuffle_exposure` (both lines: identity and the bound).
* `reshuffleDev_boundedDiff` : replacing `σ_j` moves the deviation by at most `2‖a_j - ā_j 𝟙‖`.
* `reshuffle_memory_pi`, `reshuffle_memory` : the two-line inequality with probability `≥ 1-η`.
-/
import EMA.Generalization.ExposureConcentration

namespace EMA

open MeasureTheory ProbabilityTheory Real Finset

noncomputable section

/-- Discrete σ-algebra on the finite group `Perm (Fin N)`. -/
instance permMeasurableSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

instance permDiscreteMeasurableSpace (N : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin N)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Uniform law on `Perm (Fin N)`. -/
def unifPerm (N : ℕ) : Measure (Equiv.Perm (Fin N)) := Measure.uniformOfFinset Finset.univ

lemma unifPerm_real_singleton (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (unifPerm N).real {σ} = ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ)⁻¹ := by
  simp [unifPerm, Measure.real]

instance (N : ℕ) : IsProbabilityMeasure (unifPerm N) := by
  constructor
  rw [unifPerm, Measure.uniformOfFinset_apply]
  have hN : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self hN (ENNReal.natCast_ne_top _)

lemma integral_unifPerm (N : ℕ) (f : Equiv.Perm (Fin N) → ℝ) :
    ∫ σ, f σ ∂unifPerm N = ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ)⁻¹ * ∑ σ, f σ := by
  rw [integral_fintype .of_finite]
  simp [unifPerm_real_singleton, Finset.mul_sum]

/-- Averaging over all permutations: `∑_σ f(σ k) = (|Perm| / N) ∑_l f l`. -/
lemma sum_perm_apply {N : ℕ} [NeZero N] (f : Fin N → ℝ) (k : Fin N) :
    ∑ σ : Equiv.Perm (Fin N), f (σ k)
      = ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) / N * ∑ l, f l := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hconst : ∀ k' : Fin N, ∑ σ : Equiv.Perm (Fin N), f (σ k) = ∑ σ : Equiv.Perm (Fin N), f (σ k') := by
    intro k'
    calc ∑ σ : Equiv.Perm (Fin N), f (σ k)
        = ∑ σ : Equiv.Perm (Fin N), (fun τ : Equiv.Perm (Fin N) => f (τ k'))
            (Equiv.mulRight (Equiv.swap k k') σ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      _ = ∑ σ : Equiv.Perm (Fin N), f (σ k') :=
          Equiv.sum_comp (Equiv.mulRight (Equiv.swap k k')) (fun τ : Equiv.Perm (Fin N) => f (τ k'))
  have htot : ∑ k' : Fin N, ∑ σ : Equiv.Perm (Fin N), f (σ k')
      = ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) * ∑ l, f l := by
    rw [Finset.sum_comm]
    simp_rw [fun σ : Equiv.Perm (Fin N) => Equiv.sum_comp σ f]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk : ∑ k' : Fin N, ∑ σ : Equiv.Perm (Fin N), f (σ k')
      = (N : ℝ) * ∑ σ : Equiv.Perm (Fin N), f (σ k) := by
    simp_rw [← hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hN, mul_comm, ← hk, htot]

/-- For a uniform permutation, `E f(σ k) = N⁻¹ ∑_l f l`. -/
lemma integral_unifPerm_apply {N : ℕ} [NeZero N] (f : Fin N → ℝ) (k : Fin N) :
    ∫ σ, f (σ k) ∂unifPerm N = (N : ℝ)⁻¹ * ∑ l, f l := by
  have hc : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [integral_unifPerm, sum_perm_apply]
  field_simp

variable {n N : ℕ}

/-- `n` independent uniform permutations. -/
abbrev unifPermPi (n N : ℕ) : Measure (Fin n → Equiv.Perm (Fin N)) :=
  Measure.pi fun _ => unifPerm N

lemma integral_unifPermPi_coord (j : Fin n) (g : Equiv.Perm (Fin N) → ℝ) :
    ∫ y, g (y j) ∂unifPermPi n N = ∫ σ, g σ ∂unifPerm N :=
  integral_comp_eval (μ := fun _ : Fin n => unifPerm N) (f := g)
    (Measurable.of_discrete).aestronglyMeasurable

lemma integral_unifPermPi_coord_mul {i j : Fin n} (hij : i ≠ j) (f g : Equiv.Perm (Fin N) → ℝ) :
    ∫ y, f (y i) * g (y j) ∂unifPermPi n N
      = (∫ y, f (y i) ∂unifPermPi n N) * ∫ y, g (y j) ∂unifPermPi n N := by
  have hind := (iIndepFun_pi (μ := fun _ : Fin n => unifPerm N) (X := fun _ σ => σ)
    (fun _ => aemeasurable_id)).indepFun hij
  have h2 := hind.comp (Measurable.of_discrete (f := f)) (Measurable.of_discrete (f := g))
  have := h2.integral_mul_eq_mul_integral
    ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply i)).aestronglyMeasurable
    ((Measurable.of_discrete (f := g)).comp (measurable_pi_apply j)).aestronglyMeasurable
  simpa [Function.comp_def] using this

/-- Exposure under reshuffling, `x = ∑_j P_j a_j` with `(P_j a_j)_k = a_{j, σ_j(k)}`. -/
def reshuffleVec (a : Fin n → Fin N → ℝ) (y : Fin n → Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k => ∑ j, a j (y j k)

/-- Centered deviation `‖x - (∑_{j,l} a_{j,l}/N) 𝟙‖`. -/
def reshuffleDev (a : Fin n → Fin N → ℝ) (y : Fin n → Equiv.Perm (Fin N)) : ℝ :=
  ‖reshuffleVec a y - ((∑ j, ∑ l, a j l) / N) • onesVec N‖

/-- `V = ∑_j (∑_l a_{j,l}² - (∑_l a_{j,l})²/N)`. -/
def epochVar (a : Fin n → Fin N → ℝ) : ℝ :=
  ∑ j, (∑ l, a j l ^ 2 - (∑ l, a j l) ^ 2 / N)

/-- Within-epoch centered weights `a_{j,l} - (∑_l a_{j,l})/N`. -/
def epochCen (a : Fin n → Fin N → ℝ) (j : Fin n) (l : Fin N) : ℝ :=
  a j l - (∑ l', a j l') / N

lemma reshuffleDev_coord (a : Fin n → Fin N → ℝ) (y : Fin n → Equiv.Perm (Fin N)) (k : Fin N) :
    (reshuffleVec a y - ((∑ j, ∑ l, a j l) / N) • onesVec N) k = ∑ j, epochCen a j (y j k) := by
  simp only [reshuffleVec, onesVec, epochCen, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    mul_one, Finset.sum_sub_distrib, Finset.sum_div]

lemma reshuffleDev_sq (a : Fin n → Fin N → ℝ) (y : Fin n → Equiv.Perm (Fin N)) :
    reshuffleDev a y ^ 2 = ∑ k, (∑ j, epochCen a j (y j k)) ^ 2 := by
  rw [reshuffleDev, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [reshuffleDev_coord, Real.norm_eq_abs, sq_abs]

lemma sum_epochCen [NeZero N] (a : Fin n → Fin N → ℝ) (j : Fin n) : ∑ l, epochCen a j l = 0 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [epochCen, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma sum_epochCen_sq [NeZero N] (a : Fin n → Fin N → ℝ) (j : Fin n) :
    ∑ l, epochCen a j l ^ 2 = ∑ l, a j l ^ 2 - (∑ l, a j l) ^ 2 / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set S := ∑ l, a j l
  have hpt : ∀ l, epochCen a j l ^ 2 = a j l ^ 2 - 2 * (S / N) * a j l + (S / N) ^ 2 := by
    intro l; simp only [epochCen, S]; ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma epochVar_eq [NeZero N] (a : Fin n → Fin N → ℝ) :
    epochVar a = ∑ j, ∑ l, epochCen a j l ^ 2 := by
  simp only [epochVar, sum_epochCen_sq]

lemma epochVar_nonneg [NeZero N] (a : Fin n → Fin N → ℝ) : 0 ≤ epochVar a := by
  rw [epochVar_eq]; positivity

/-- `eq:reshuffle_exposure`, identity: `E‖x - (∑a/N)𝟙‖² = ∑_j (∑_l a_{j,l}² - (∑_l a_{j,l})²/N)`
(any real weights). -/
theorem reshuffle_second_moment [NeZero N] (a : Fin n → Fin N → ℝ) :
    ∫ y, reshuffleDev a y ^ 2 ∂unifPermPi n N = epochVar a := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hexp : (fun y => reshuffleDev a y ^ 2) = fun y => ∑ k, ∑ i, ∑ j,
      epochCen a i (y i k) * epochCen a j (y j k) := by
    funext y
    rw [reshuffleDev_sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have hint : ∀ (f : (Fin n → Equiv.Perm (Fin N)) → ℝ), Integrable f (unifPermPi n N) :=
    fun f => .of_finite
  have hcov : ∀ k i j, ∫ y, epochCen a i (y i k) * epochCen a j (y j k) ∂unifPermPi n N
      = if i = j then (N : ℝ)⁻¹ * ∑ l, epochCen a j l ^ 2 else 0 := by
    intro k i j
    split_ifs with hij
    · subst hij
      simp_rw [← sq]
      rw [integral_unifPermPi_coord i (fun σ => epochCen a i (σ k) ^ 2),
        integral_unifPerm_apply (fun l => epochCen a i l ^ 2)]
    · rw [integral_unifPermPi_coord_mul hij (fun σ => epochCen a i (σ k))
        (fun σ => epochCen a j (σ k)), integral_unifPermPi_coord i (fun σ => epochCen a i (σ k)),
        integral_unifPerm_apply (epochCen a i), sum_epochCen]
      ring
  rw [hexp, integral_finsetSum _ fun k _ => hint _]
  simp_rw [integral_finsetSum _ fun _ _ => hint _, hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm, epochVar_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Second line of `eq:reshuffle_exposure`: for nonnegative weights,
`∑_j (∑_l a_{j,l}² - (∑_l a_{j,l})²/N) ≤ (1 - 1/N) ∑_{j,l} a_{j,l}²`. -/
lemma epochVar_le [NeZero N] (a : Fin n → Fin N → ℝ) (ha : ∀ j l, 0 ≤ a j l) :
    epochVar a ≤ (1 - 1 / (N : ℝ)) * ∑ j, ∑ l, a j l ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [epochVar, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : ∑ l, a j l ^ 2 ≤ (∑ l, a j l) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    calc ∑ l, a j l ^ 2 = ∑ l, a j l * a j l := by simp [sq]
      _ ≤ ∑ l, ∑ l', a j l * a j l' := by
        refine Finset.sum_le_sum fun l _ => ?_
        exact Finset.single_le_sum (f := fun l' => a j l * a j l')
          (fun l' _ => mul_nonneg (ha j l) (ha j l')) (Finset.mem_univ l)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have : (∑ l, a j l ^ 2) / N ≤ (∑ l, a j l) ^ 2 / N := div_le_div_of_nonneg_right hsq hN.le
  linarith

/-- `‖(c ∘ σ)‖ = ‖c‖` in `ℝ^N`. -/
lemma norm_permVec (σ : Equiv.Perm (Fin N)) (c : Fin N → ℝ) :
    ‖(WithLp.toLp 2 (fun k => c (σ k)) : EuclideanSpace ℝ (Fin N))‖ = √(∑ l, c l ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Equiv.sum_comp σ (fun l => c l ^ 2)]

/-- Replacing only `σ_j` changes the centered deviation by at most
`2 √(∑_l a_{j,l}² - (∑_l a_{j,l})²/N)`. -/
theorem reshuffleDev_boundedDiff [NeZero N] (a : Fin n → Fin N → ℝ) :
    BoundedDiff (reshuffleDev (N := N) a) (fun j => 2 * √(∑ l, epochCen a j l ^ 2)) := by
  intro y j w
  set y' := Function.update y j w
  have h1 : |reshuffleDev a y - reshuffleDev a y'| ≤ ‖reshuffleVec a y - reshuffleVec a y'‖ := by
    unfold reshuffleDev
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    congr 1
    abel
  refine h1.trans ?_
  have hdiff : reshuffleVec a y - reshuffleVec a y'
      = (WithLp.toLp 2 (fun k => epochCen a j (y j k)) : EuclideanSpace ℝ (Fin N))
        - WithLp.toLp 2 (fun k => epochCen a j (w k)) := by
    ext k
    simp only [reshuffleVec, PiLp.sub_apply, ← Finset.sum_sub_distrib, epochCen]
    rw [Finset.sum_eq_single j]
    · simp [y']
    · intro i _ hi
      simp [y', Function.update_of_ne hi]
    · simp
  rw [hdiff]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_permVec (y j) (epochCen a j), norm_permVec w (epochCen a j)]
  ring

/-- `lem:reshuffle_memory` on the product space of `n` independent uniform permutations: for
`η > 0`, with probability at least `1 - η`,
`‖x - (∑_{j,l} a_{j,l}/N)𝟙‖ ≤ (1 + √(2 log(1/η))) √V`, and (for `a ≥ 0`)
`(1 + √(2 log(1/η))) √V ≤ (1 + √(2 log(1/η))) √((1 - 1/N) ∑_{j,l} a_{j,l}²)`.
The probabilistic bound holds for arbitrary real weights. -/
theorem reshuffle_memory_pi [NeZero N] (a : Fin n → Fin N → ℝ) (ha : ∀ j l, 0 ≤ a j l) {η : ℝ}
    (hη0 : 0 < η) :
    1 - η ≤ (unifPermPi n N).real {y | reshuffleDev a y
        ≤ (1 + √(2 * Real.log (1 / η))) * √(epochVar a)} ∧
    (1 + √(2 * Real.log (1 / η))) * √(epochVar a)
      ≤ (1 + √(2 * Real.log (1 / η))) * √((1 - 1 / (N : ℝ)) * ∑ j, ∑ l, a j l ^ 2) := by
  refine ⟨?_, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (epochVar_le a ha)) (by positivity)⟩
  set V := epochVar a with hVdef
  set bound := (1 + √(2 * Real.log (1 / η))) * √V with hbdef
  by_cases hη1 : 1 ≤ η
  · exact (sub_nonpos.2 hη1).trans measureReal_nonneg
  rw [not_le] at hη1
  have hmain : (unifPermPi n N).real {y | bound < reshuffleDev a y} ≤ η := by
    rcases eq_or_lt_of_le (epochVar_nonneg a : 0 ≤ V) with hV | hV
    · -- `V = 0`: every epoch is constant, the centered exposure vanishes
      have hc0 : ∀ j l, epochCen a j l = 0 := by
        intro j l
        have hsum : ∑ j, ∑ l, epochCen a j l ^ 2 = 0 := by rw [← epochVar_eq]; exact hV.symm
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun l _ => sq_nonneg (epochCen a j l)).1 hsum j (Finset.mem_univ j)
        have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (epochCen a j l)).1 hj l
          (Finset.mem_univ l)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hl
      have hempty : {y : Fin n → Equiv.Perm (Fin N) | bound < reshuffleDev a y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have : reshuffleDev a y = 0 := by
          have h2 := reshuffleDev_sq a y
          simp only [hc0, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow] at h2
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
        rw [this, hbdef]
        positivity
      rw [hempty]
      simp [hη0.le]
    · -- McDiarmid with `c_j = 2 ‖a_j - ā_j 𝟙‖`
      have hbd := reshuffleDev_boundedDiff (N := N) a
      have hsub := hasSubgaussianMGF_of_boundedDiff (fun _ : Fin n => unifPerm N)
        (Measurable.of_discrete (f := reshuffleDev (N := N) a)) hbd
      have hc2 : ∑ j, (2 * √(∑ l, epochCen a j l ^ 2)) ^ 2 = 4 * V := by
        rw [hVdef, epochVar_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        norm_num
      have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
      set u := √(2 * Real.log (1 / η)) * √V with hudef
      have hu0 : 0 ≤ u := by positivity
      have htail := hsub.measure_ge_le hu0
      rw [hc2, Real.coe_toNNReal _ (by positivity)] at htail
      have hexp : -u ^ 2 / (2 * (4 * V / 4)) = -Real.log (1 / η) := by
        have hV' : V ≠ 0 := hV.ne'
        rw [hudef, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hV.le]
        field_simp
        ring
      rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one] at htail
      -- `E dev ≤ √V`
      set E := ∫ y, reshuffleDev a y ∂unifPermPi n N
      have hE : E ≤ √V := by
        have h2 := sq_integral_le_integral_sq (μ := unifPermPi n N) (f := reshuffleDev a)
          .of_finite .of_finite
        rw [reshuffle_second_moment] at h2
        calc E ≤ |E| := le_abs_self _
          _ = √(E ^ 2) := (Real.sqrt_sq_eq_abs E).symm
          _ ≤ √V := Real.sqrt_le_sqrt h2
      refine le_trans (measureReal_mono ?_) htail
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [hbdef, add_mul, one_mul] at hy
      linarith
  have hcompl : {y | reshuffleDev (N := N) a y ≤ bound} = {y | bound < reshuffleDev a y}ᶜ := by
    ext y; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith

/-- `lem:reshuffle_memory` for independent uniform permutations `σ_j : Ω → Perm (Fin N)` on an
arbitrary probability space (`iIndepFun σ P`, each with law `unifPerm N`). -/
theorem reshuffle_memory [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : Fin n → Ω → Equiv.Perm (Fin N)} (hσ : ∀ j, Measurable (σ j))
    (hind : iIndepFun σ P) (hunif : ∀ j, P.map (σ j) = unifPerm N)
    (a : Fin n → Fin N → ℝ) (ha : ∀ j l, 0 ≤ a j l) {η : ℝ} (hη0 : 0 < η) :
    1 - η ≤ P.real {ω | ‖reshuffleVec a (fun j => σ j ω) - ((∑ j, ∑ l, a j l) / N) • onesVec N‖
        ≤ (1 + √(2 * Real.log (1 / η))) * √(∑ j, (∑ l, a j l ^ 2 - (∑ l, a j l) ^ 2 / N))} ∧
    (1 + √(2 * Real.log (1 / η))) * √(∑ j, (∑ l, a j l ^ 2 - (∑ l, a j l) ^ 2 / N))
      ≤ (1 + √(2 * Real.log (1 / η))) * √((1 - 1 / (N : ℝ)) * ∑ j, ∑ l, a j l ^ 2) := by
  obtain ⟨hpi, hdet⟩ := reshuffle_memory_pi (N := N) a ha hη0
  refine ⟨?_, hdet⟩
  have hlaw := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hσ j).aemeasurable)).1 hind
  simp_rw [hunif] at hlaw
  have hσv : Measurable fun ω j => σ j ω := measurable_pi_iff.mpr hσ
  have := map_measureReal_apply (μ := P) hσv (s := {y | reshuffleDev (N := N) a y
      ≤ (1 + √(2 * Real.log (1 / η))) * √(epochVar a)}) (Set.toFinite _).measurableSet
  rw [hlaw] at this
  rw [this] at hpi
  exact hpi

end

end EMA
