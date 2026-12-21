/-
`thm:explicit_signed_gap`, history bound the historical-potential bound in the proof of D.8.

Projected minibatch SGD with a data-independent seed `θ ∼ Q` that fixes the initialization
`w₀ θ ∈ W` and the schedule `sched θ t l ∈ Fin N` (draw `l` of batch `t`). "Independent uniform
sampling with replacement" is the hypothesis `SchedUniform`: for every `t`, the batch
`sched θ t` is independent of the initialization and of the earlier batches, and its `b` draws are
i.i.d. uniform on `Fin N`.

The history runs on a dataset `ds d` selected from data `d ∼ ρ` (on the coupled space,
`d = (S, Z')` and `ds d = S` or `ds d = S_i`). The natural filtration is
`𝓕_t = σ(w₀, J_0, …, J_{t-1}, d)` (`schedFiltration`), and the projected update direction is
`u_t = (w_t - w_{t+1})/α = 𝒜_t(g_t)` with `𝒜_t(g) = (w_t - Π_W(w_t - αg))/α`.

* `history_constant_of_variance` : the constant-step bound `eq:history_constant_explicit` from
  an integrated variance bound `E‖u_t - E[u_t|𝓕_t]‖² ≤ v` (here `v = σ²/b₀`, `κ = 1`).
* `integral_batch_dev_sq` : `E_J‖b⁻¹∑_l y_{J_l} - ȳ‖² = b⁻¹ N⁻¹ ∑_k ‖y_k - ȳ‖²` for i.i.d.
  uniform draws (the minibatch variance under uniform sampling from the dataset).
* `psgd_update_variance` : `E‖u_t - E[u_t|𝓕_t]‖² ≤ σ²/b₀`.
* `psgd_condMean_le` : `U = G` is admissible.
* `signed_gap_history` : the historical-potential bound in the proof of D.8 for both coupled histories.
-/
import EMA.Generalization.SignedGapFirst
import EMA.Generalization.ExposureConcentration
import EMA.Geometry.StochasticHistory

namespace EMA

open MeasureTheory Finset
open scoped RealInnerProductSpace

noncomputable section

/-! ### The constant-step bound from an integrated variance bound -/

section ConstantStep

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `eq:history_constant_explicit` with `κ²σ²/b₀` replaced by any bound `v` on the integrated
conditional variance `E‖u_t - E[u_t|𝓕_t]‖²`:
`E c_T ≤ α²β/2 (U√F₁/(1-β) + (F₂ min{G², v})^{1/2})²`. -/
theorem history_constant_of_variance [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℝ} (hα : 0 ≤ α)
    (w₀ : Ω → E) {u : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) {v : ℝ}
    (hv : ∀ t, ∫ ω, ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 ∂μ ≤ v)
    {U : ℝ} (hU : ∀ t, √(∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) ≤ U) (T : ℕ) :
    ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
      ≤ α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
          / (1 - β)
        + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) v)) ^ 2 := by
  have hu : ∀ t, MemLp (u t) 2 μ := memLp_of_bounded_updates ℱ hadapt hG
  have hmn := history_mean_noise_of_variance ℱ hβ0 hβ1 w₀ (α := fun _ => α) (fun _ => hα)
    hadapt hu hG (fun _ => v) hv T
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv 0)
  have hβ2 : β ^ 2 ≠ 1 := by nlinarith
  have h1β : 0 < 1 - β := by linarith
  set F1 := (1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T with hF1
  set F2 := (1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) with hF2
  set mm := min (G ^ 2) v with hmm
  have hK : ∀ i j, 0 ≤ histKernel β T i j := histKernel_nonneg hβ0.le hβ1.le T
  have hKsum := kernel_sum_eq hβ0.ne' hβ1.ne T
  have hKtr := kernel_trace_eq hβ2 T
  have hKtr0 : 0 ≤ ∑ t ∈ range T, histKernel β T t t := sum_nonneg fun t _ => hK t t
  have hF1_0 : 0 ≤ F1 := by
    have e : F1 = (1 - β) ^ 2 / β * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j := by
      rw [hKsum]; field_simp; rw [hF1]; ring
    rw [e]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => hK i j)
  have hF2_eq : ∑ t ∈ range T, histKernel β T t t = β * F2 := by
    rw [hKtr, hF2]; ring
  have hF2_0 : 0 ≤ F2 := by
    have : 0 ≤ β * F2 := hF2_eq ▸ hKtr0
    exact (mul_nonneg_iff_of_pos_left hβ0).1 this
  have hmm0 : 0 ≤ mm := le_min (sq_nonneg _) hv0
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU 0)
  set M := ∑ i ∈ range T, ∑ j ∈ range T, α * α * histKernel β T i j
    * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ) with hM
  have hMle : M ≤ (α * √β * U * √F1 / (1 - β)) ^ 2 := by
    have h1 : M ≤ α ^ 2 * U ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h0 : 0 ≤ α * α * histKernel β T i j := mul_nonneg (mul_self_nonneg α) (hK i j)
      have := mul_le_mul (hU i) (hU j) (Real.sqrt_nonneg _) hU0
      have := mul_le_mul_of_nonneg_left this h0
      nlinarith
    have e : (α * √β * U * √F1 / (1 - β)) ^ 2
        = α ^ 2 * U ^ 2 * ∑ i ∈ range T, ∑ j ∈ range T, histKernel β T i j := by
      rw [hKsum, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt hF1_0]
      field_simp
      rw [hF1]; ring
    rw [e]; exact h1
  set Nn := ∑ t ∈ range T, α ^ 2 * histKernel β T t t
    * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) v with hNn
  have hNle : Nn ≤ (α * √β * √(F2 * mm)) ^ 2 := by
    have h1 : Nn ≤ α ^ 2 * mm * ∑ t ∈ range T, histKernel β T t t := by
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      have hx : 0 ≤ ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hmin : min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) v ≤ mm :=
        min_le_min (by linarith) le_rfl
      have h0 : 0 ≤ α ^ 2 * histKernel β T t t := mul_nonneg (sq_nonneg _) (hK t t)
      have := mul_le_mul_of_nonneg_left hmin h0
      nlinarith
    have e : (α * √β * √(F2 * mm)) ^ 2 = α ^ 2 * mm * ∑ t ∈ range T, histKernel β T t t := by
      rw [hF2_eq, mul_pow, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt (mul_nonneg hF2_0 hmm0)]
      ring
    rw [e]; exact h1
  refine hmn.trans ?_
  have hsM : √M ≤ α * √β * U * √F1 / (1 - β) := by
    rw [Real.sqrt_le_left (by positivity)]; exact hMle
  have hsN : √Nn ≤ α * √β * √(F2 * mm) := by
    rw [Real.sqrt_le_left (by positivity)]; exact hNle
  have hsum := add_le_add hsM hsN
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  have e : (α * √β * U * √F1 / (1 - β) + α * √β * √(F2 * mm)) ^ 2
      = α ^ 2 * β * (U * √F1 / (1 - β) + √(F2 * mm)) ^ 2 := by
    rw [show α * √β * U * √F1 / (1 - β) + α * √β * √(F2 * mm)
        = (α * √β) * (U * √F1 / (1 - β) + √(F2 * mm)) by ring, mul_pow, mul_pow,
      Real.sq_sqrt hβ0.le]
  rw [e] at hsq
  simp only [hM, hNn] at hsq
  linarith

end ConstantStep

/-! ### Minibatch variance under uniform sampling from the dataset -/

section Batch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N b : ℕ}

/-- `E_J ‖b⁻¹ ∑_l y_{J_l} - ȳ‖² = b⁻¹ N⁻¹ ∑_k ‖y_k - ȳ‖²` for `b` i.i.d. uniform draws
`J_l ∈ Fin N`, `ȳ = N⁻¹ ∑_k y_k`. -/
theorem integral_batch_dev_sq [NeZero N] (hb : 0 < b) (y : Fin N → E) :
    ∫ J, ‖(b : ℝ)⁻¹ • ∑ l, y (J l) - (N : ℝ)⁻¹ • ∑ k, y k‖ ^ 2 ∂unifPi b N
      = (b : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ k, ‖y k - (N : ℝ)⁻¹ • ∑ j, y j‖ ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  set ybar := (N : ℝ)⁻¹ • ∑ k, y k with hybar
  set z : Fin N → E := fun k => y k - ybar with hz
  have hzsum : ∑ k, z k = 0 := by
    simp only [hz, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, hybar]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul, sub_self]
  have hdev : ∀ J : Fin b → Fin N,
      (b : ℝ)⁻¹ • ∑ l, y (J l) - ybar = (b : ℝ)⁻¹ • ∑ l, z (J l) := by
    intro J
    simp only [hz, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hbr, one_smul]
  have hsq : ∀ J : Fin b → Fin N, ‖(b : ℝ)⁻¹ • ∑ l, z (J l)‖ ^ 2
      = (b : ℝ)⁻¹ ^ 2 * ∑ l, ∑ l', ⟪z (J l), z (J l')⟫ := by
    intro J
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  have hint : ∀ f : (Fin b → Fin N) → ℝ, Integrable f (unifPi b N) := fun f => .of_finite
  have hpair : ∀ l l' : Fin b, ∫ J, ⟪z (J l), z (J l')⟫ ∂unifPi b N
      = if l = l' then (N : ℝ)⁻¹ * ∑ k, ‖z k‖ ^ 2 else 0 := by
    intro l l'
    split_ifs with hll
    · subst hll
      simp_rw [real_inner_self_eq_norm_sq]
      exact integral_unifPi_coord l (fun i => ‖z i‖ ^ 2)
    · have hexp : ∀ J : Fin b → Fin N, ⟪z (J l), z (J l')⟫
          = ∑ k, ∑ k', ⟪z k, z k'⟫
              * ((if J l = k then (1 : ℝ) else 0) * (if J l' = k' then (1 : ℝ) else 0)) := by
        intro J
        simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
      simp_rw [hexp]
      rw [integral_finsetSum _ fun k _ => hint _]
      have hk : ∀ k k' : Fin N, ∫ J, ⟪z k, z k'⟫
          * ((if J l = k then (1 : ℝ) else 0) * (if J l' = k' then (1 : ℝ) else 0)) ∂unifPi b N
          = ⟪z k, z k'⟫ * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
        intro k k'
        rw [integral_const_mul,
          integral_unifPi_coord_mul (f := fun i => if i = k then (1 : ℝ) else 0)
            (g := fun i => if i = k' then (1 : ℝ) else 0) hll,
          integral_unifPi_coord l (fun i => if i = k then (1 : ℝ) else 0),
          integral_unifPi_coord l' (fun i => if i = k' then (1 : ℝ) else 0)]
        simp
      simp_rw [integral_finsetSum _ fun k' _ => hint _, hk]
      have : ∑ k, ∑ k', ⟪z k, z k'⟫ * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹)
          = ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ⟪∑ k, z k, ∑ k', z k'⟫ := by
        rw [sum_inner, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [inner_sum, mul_sum]
        exact sum_congr rfl fun k' _ => by ring
      rw [this, hzsum, inner_zero_left, mul_zero]
  simp_rw [hdev, hsq]
  rw [integral_const_mul, integral_finsetSum _ fun l _ => hint _]
  simp_rw [integral_finsetSum _ fun l' _ => hint _, hpair]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  rfl

end Batch

/-! ### The seed model: independent uniform sampling with replacement -/

section Model

variable {Θ 𝒵 D : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] [MeasurableSpace D] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The initialization and the first `t` batches `(w₀, J_0, …, J_{t-1})`. -/
def schedPrefix (w₀ : Θ → E) (sched : Θ → ℕ → Fin b → Fin N) (t : ℕ) (θ : Θ) :
    E × (Fin t → Fin b → Fin N) :=
  (w₀ θ, fun s => sched θ (s : ℕ))

/-- **Independent uniform sampling with replacement** (independent of the initialization): for
every `t`, the batch `J_t = sched θ t` is independent of `(w₀, J_0, …, J_{t-1})` and its `b`
draws are i.i.d. uniform on `Fin N`. -/
def SchedUniform (Q : Measure Θ) (w₀ : Θ → E) (sched : Θ → ℕ → Fin b → Fin N) : Prop :=
  ∀ t, Q.map (fun θ => (schedPrefix w₀ sched t θ, sched θ t))
    = (Q.map (schedPrefix w₀ sched t)).prod (unifPi b N)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Non-vacuity of `SchedUniform`: the canonical model, an i.i.d. sequence of uniform batches
`θ = (J_0, J_1, …) ∼ (Unif(Fin N)^b)^ℕ` (Mathlib's `Measure.infinitePi`) with a deterministic
initialization `w`, satisfies it. -/
lemma schedUniform_iid [NeZero N] (w : E) :
    SchedUniform (Measure.infinitePi fun _ : ℕ => unifPi b N)
      (fun _ : ℕ → Fin b → Fin N => w) (fun θ t => θ t) := by
  intro t
  set Q := Measure.infinitePi fun _ : ℕ => unifPi b N
  have hind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (θ : ℕ → Fin b → Fin N) => θ i) Q :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ω => ω) (fun _ => measurable_id)
  have h2 := hind.indepFun_finset (range t) {t} (by simp) (fun i => measurable_pi_apply i)
  have hf1 : Measurable fun v : (↥(range t) → Fin b → Fin N) =>
      ((w, fun s : Fin t => v ⟨s, mem_range.2 s.2⟩) : E × (Fin t → Fin b → Fin N)) :=
    measurable_const.prodMk (measurable_pi_iff.2 fun s => measurable_pi_apply _)
  have hg1 : Measurable fun v : (↥({t} : Finset ℕ) → Fin b → Fin N) =>
      v ⟨t, mem_singleton_self t⟩ := measurable_pi_apply _
  have h3 : ProbabilityTheory.IndepFun
      (schedPrefix (fun _ : ℕ → Fin b → Fin N => w) (fun θ t => θ t) t)
      (fun θ : ℕ → Fin b → Fin N => θ t) Q := h2.comp hf1 hg1
  have hpre : Measurable (schedPrefix (fun _ : ℕ → Fin b → Fin N => w) (fun θ t => θ t) t) :=
    measurable_const.prodMk (measurable_pi_iff.2 fun s => measurable_pi_apply _)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hpre.aemeasurable
    (measurable_pi_apply t).aemeasurable).1 h3]
  congr 1
  exact Measure.infinitePi_map_eval _ t

/-- Observation at time `t` on `Θ × D`: the seed prefix and the data. -/
def schedObs (w₀ : Θ → E) (sched : Θ → ℕ → Fin b → Fin N) (t : ℕ) (ω : Θ × D) :
    (E × (Fin t → Fin b → Fin N)) × D :=
  (schedPrefix w₀ sched t ω.1, ω.2)

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma measurable_schedPrefix {w₀ : Θ → E} (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) (t : ℕ) :
    Measurable (schedPrefix w₀ sched t) :=
  hw₀.prodMk (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun l => hsched s l)

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma measurable_schedObs {w₀ : Θ → E} (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) (t : ℕ) :
    Measurable (schedObs (D := D) w₀ sched t) :=
  ((measurable_schedPrefix hw₀ hsched t).comp measurable_fst).prodMk measurable_snd

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma schedObs_restrict (w₀ : Θ → E) (sched : Θ → ℕ → Fin b → Fin N) {s t : ℕ} (h : s ≤ t) :
    schedObs (D := D) w₀ sched s
      = (fun q : (E × (Fin t → Fin b → Fin N)) × D =>
          ((q.1.1, fun r : Fin s => q.1.2 (Fin.castLE h r)), q.2)) ∘ schedObs w₀ sched t :=
  rfl

/-- The natural filtration `𝓕_t = σ(w₀, J_0, …, J_{t-1}, d)`. -/
def schedFiltration (w₀ : Θ → E) (sched : Θ → ℕ → Fin b → Fin N) (hw₀ : Measurable w₀)
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) :
    Filtration ℕ (inferInstance : MeasurableSpace (Θ × D)) where
  seq t := MeasurableSpace.comap (schedObs (D := D) w₀ sched t) inferInstance
  mono' s t h := by
    show MeasurableSpace.comap (schedObs w₀ sched s) _ ≤ MeasurableSpace.comap _ _
    rw [schedObs_restrict w₀ sched h, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
    exact (measurable_fst.comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp
        (measurable_snd.comp measurable_fst)) |>.prodMk measurable_snd
  le' t := (measurable_schedObs hw₀ hsched t).comap_le

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma measurable_of_schedObs {X : Type*} [MeasurableSpace X] {w₀ : Θ → E} (hw₀ : Measurable w₀)
    {sched : Θ → ℕ → Fin b → Fin N} (hsched : ∀ t l, Measurable fun θ => sched θ t l) {t : ℕ}
    {f : Θ × D → X} (g : (E × (Fin t → Fin b → Fin N)) × D → X) (hg : Measurable g)
    (hf : f = g ∘ schedObs w₀ sched t) :
    Measurable[schedFiltration (D := D) w₀ sched hw₀ hsched t] f := by
  rw [hf]
  exact hg.comp (comap_measurable _)

/-- Extension of a finite schedule prefix (unused batches select index `0`). -/
def extSched [NeZero N] {t : ℕ} (J : Fin t → Fin b → Fin N) : ℕ → Fin b → Fin N :=
  fun s => if h : s < t then J ⟨s, h⟩ else fun _ => 0

lemma measurable_extSched [NeZero N] {X : Type*} [MeasurableSpace X] {t : ℕ}
    {J : X → Fin t → Fin b → Fin N} (hJ : Measurable J) (s : ℕ) (l : Fin b) :
    Measurable fun x => extSched (J x) s l := by
  unfold extSched
  by_cases h : s < t
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply l).comp ((measurable_pi_apply _).comp hJ)
  · simp only [h, ↓reduceDIte]
    exact measurable_const

variable {W : Set E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma psgd_congr_sched {grad : E → 𝒵 → E} {α : ℝ} {w₀ : E} {J J' : ℕ → Fin b → Fin N}
    (S : Fin N → 𝒵) {t : ℕ} (h : ∀ s < t, J s = J' s) :
    psgd W grad α w₀ J S t = psgd W grad α w₀ J' S t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [psgd]
    rw [ih (fun s hs => h s (by omega)), h t (by omega)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma psgd_eq_extSched [NeZero N] {grad : E → 𝒵 → E} {α : ℝ} {w₀ : E} (J : ℕ → Fin b → Fin N)
    (S : Fin N → 𝒵) {s t : ℕ} (h : s ≤ t) :
    psgd W grad α w₀ J S s = psgd W grad α w₀ (extSched fun r : Fin t => J r) S s :=
  psgd_congr_sched S fun r hr => by simp [extSched, show r < t by omega]

lemma measurable_psgd_ext [NeZero N] {X : Type*} [MeasurableSpace X] (hne : W.Nonempty)
    (hcl : IsClosed W) (hcv : Convex ℝ W) {grad : E → 𝒵 → E}
    (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2) (α : ℝ) {t : ℕ}
    {w : X → E} (hw : Measurable w) {J : X → Fin t → Fin b → Fin N} (hJ : Measurable J)
    {S : X → Fin N → 𝒵} (hS : Measurable S) (s : ℕ) :
    Measurable fun x => psgd W grad α (w x) (extSched (J x)) (S x) s :=
  (measurable_psgd hne hcl hcv hgrad α hw (fun s l => measurable_extSched hJ s l) s).comp
    (measurable_id.prodMk hS)

omit [CompleteSpace E] in
lemma measurable_batchGrad {X : Type*} [MeasurableSpace X] {grad : E → 𝒵 → E}
    (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2) {w : X → E} (hw : Measurable w)
    {J : X → Fin b → Fin N} (hJ : Measurable J) {S : X → Fin N → 𝒵} (hS : Measurable S) :
    Measurable fun x => batchGrad grad (S x) (J x) (w x) := by
  unfold batchGrad
  refine Measurable.const_smul (Finset.measurable_sum _ fun l _ => ?_) _
  exact hgrad.comp (hw.prodMk ((measurable_select ((measurable_pi_apply l).comp hJ)).comp
    (measurable_id.prodMk hS)))

/-- Empirical gradient `∇𝓛_S(w) = N⁻¹ ∑_k ∇ℓ(w; S_k)`. -/
def empGrad (grad : E → 𝒵 → E) (S : Fin N → 𝒵) (w : E) : E :=
  (N : ℝ)⁻¹ • ∑ k, grad w (S k)

omit [CompleteSpace E] in
lemma measurable_empGrad {X : Type*} [MeasurableSpace X] {grad : E → 𝒵 → E}
    (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2) {w : X → E} (hw : Measurable w)
    {S : X → Fin N → 𝒵} (hS : Measurable S) :
    Measurable fun x => empGrad grad (S x) (w x) := by
  unfold empGrad
  exact Measurable.const_smul (Finset.measurable_sum _ fun k _ =>
    hgrad.comp (hw.prodMk ((measurable_pi_apply k).comp hS))) _

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma norm_empGrad_le {grad : E → 𝒵 → E} {G : ℝ} (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    [NeZero N] (S : Fin N → 𝒵) {w : E} (hw : w ∈ W) : ‖empGrad grad S w‖ ≤ G := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [empGrad, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖grad w (S k)‖ ≤ ∑ _k : Fin N, G := sum_le_sum fun k _ => hG _ w hw
    _ = N * G := by simp

/-- The history `w_t` of projected minibatch SGD on the dataset `ds d`. -/
def psgdHist (W : Set E) (grad : E → 𝒵 → E) (α : ℝ) (w₀ : Θ → E)
    (sched : Θ → ℕ → Fin b → Fin N) (ds : D → Fin N → 𝒵) (ω : Θ × D) (t : ℕ) : E :=
  psgd W grad α (w₀ ω.1) (sched ω.1) (ds ω.2) t

/-- The projected update direction `u_t = (w_t - w_{t+1})/α = 𝒜_t(g_t)`,
`𝒜_t(g) = (w_t - Π_W(w_t - αg))/α`. -/
def psgdUpd (W : Set E) (grad : E → 𝒵 → E) (α : ℝ) (w₀ : Θ → E)
    (sched : Θ → ℕ → Fin b → Fin N) (ds : D → Fin N → 𝒵) (t : ℕ) (ω : Θ × D) : E :=
  α⁻¹ • (psgdHist W grad α w₀ sched ds ω t - psgdHist W grad α w₀ sched ds ω (t + 1))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma online_psgdUpd {α : ℝ} (hα : α ≠ 0) (w : ℕ → E) :
    online (w 0) (fun _ => α) (fun t => α⁻¹ • (w t - w (t + 1))) = w := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [online_succ, ih, smul_smul, mul_inv_cancel₀ hα, one_smul, sub_sub_cancel]

lemma measurable_psgdHist_filtration [NeZero N] (hne : W.Nonempty) (hcl : IsClosed W)
    (hcv : Convex ℝ W) {grad : E → 𝒵 → E} (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    (α : ℝ) {w₀ : Θ → E} (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) {ds : D → Fin N → 𝒵}
    (hds : Measurable ds) {s t : ℕ} (h : s ≤ t) :
    Measurable[schedFiltration (D := D) w₀ sched hw₀ hsched t]
      fun ω => psgdHist W grad α w₀ sched ds ω s := by
  refine measurable_of_schedObs hw₀ hsched
    (fun q => psgd W grad α q.1.1 (extSched q.1.2) (ds q.2) s)
    (measurable_psgd_ext hne hcl hcv hgrad α (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) (hds.comp measurable_snd) s) ?_
  funext ω
  exact psgd_eq_extSched (sched ω.1) (ds ω.2) h

lemma psgdUpd_adapted [NeZero N] (hne : W.Nonempty) (hcl : IsClosed W)
    (hcv : Convex ℝ W) {grad : E → 𝒵 → E} (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    (α : ℝ) {w₀ : Θ → E} (hw₀ : Measurable w₀) {sched : Θ → ℕ → Fin b → Fin N}
    (hsched : ∀ t l, Measurable fun θ => sched θ t l) {ds : D → Fin N → 𝒵}
    (hds : Measurable ds) (t : ℕ) :
    StronglyMeasurable[schedFiltration (D := D) w₀ sched hw₀ hsched (t + 1)]
      (psgdUpd W grad α w₀ sched ds t) := by
  have h1 := measurable_psgdHist_filtration hne hcl hcv hgrad α hw₀ hsched hds
    (W := W) (Nat.le_succ t)
  have h2 := measurable_psgdHist_filtration hne hcl hcv hgrad α hw₀ hsched hds
    (W := W) (le_refl (t + 1))
  exact ((h1.sub h2).const_smul α⁻¹).stronglyMeasurable

lemma norm_psgdUpd_le (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    {grad : E → 𝒵 → E} {G α : ℝ} (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) (hb : 0 < b)
    (hα : 0 < α) {w₀ : Θ → E} (hw₀ : ∀ θ, w₀ θ ∈ W) (sched : Θ → ℕ → Fin b → Fin N)
    (ds : D → Fin N → 𝒵) (t : ℕ) (ω : Θ × D) :
    ‖psgdUpd W grad α w₀ sched ds t ω‖ ≤ G := by
  have h := psgd_step_le hne hcl hcv hG hb hα.le (hw₀ ω.1) (sched ω.1) (ds ω.2) t
  rw [psgdUpd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hα, norm_sub_rev,
    inv_mul_le_iff₀ hα]
  exact h

/-- **Update variance of projected minibatch SGD**: under independent uniform sampling with
replacement and a bound `σ²` on the conditional variance of an individual sample gradient under
uniform sampling from the dataset, `N⁻¹ ∑_k ‖∇ℓ(w_t; S_k) - ∇𝓛_S(w_t)‖² ≤ σ²` a.s. (this is
`E[‖∇ℓ(w_t; S_{J_{t,l}}) - ∇𝓛_S(w_t)‖² | 𝓕_t]`), `E‖u_t - E[u_t|𝓕_t]‖² ≤ σ²/b₀`.
(Nonexpansiveness of `Π_W` gives `κ = 1`.) -/
theorem psgd_update_variance [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (hne : W.Nonempty) (hcl : IsClosed W)
    (hcv : Convex ℝ W) {grad : E → 𝒵 → E} (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G α σ : ℝ} (hb : 0 < b) (hα : 0 < α) (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    {w₀ : Θ → E} (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    {sched : Θ → ℕ → Fin b → Fin N} (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (hlaw : SchedUniform Q w₀ sched) {ds : D → Fin N → 𝒵} (hds : Measurable ds) (t : ℕ)
    (hσ : ∀ᵐ ω ∂(Q.prod ρ), (N : ℝ)⁻¹ * ∑ k, ‖grad (psgdHist W grad α w₀ sched ds ω t) (ds ω.2 k)
      - empGrad grad (ds ω.2) (psgdHist W grad α w₀ sched ds ω t)‖ ^ 2 ≤ σ ^ 2) :
    ∫ ω, ‖psgdUpd W grad α w₀ sched ds t ω
        - (Q.prod ρ)[psgdUpd W grad α w₀ sched ds t |
            schedFiltration (D := D) w₀ sched hw₀m hsched t] ω‖ ^ 2 ∂(Q.prod ρ)
      ≤ σ ^ 2 / b := by
  set μ := Q.prod ρ with hμ
  set ℱ := schedFiltration (D := D) w₀ sched hw₀m hsched with hℱ
  set u := psgdUpd W grad α w₀ sched ds t with hu_def
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hPm : Measurable (metricProj W) :=(lipschitzWith_metricProj hne hcl hcv).continuous.measurable
  -- the history at time `t` as a function of the observation
  set V : (E × (Fin t → Fin b → Fin N)) × D → E := fun q =>
    psgd W grad α (metricProj W q.1.1) (extSched q.1.2) (ds q.2) t with hV
  have hVm : Measurable V := measurable_psgd_ext hne hcl hcv hgrad α
    (hPm.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst)
    (hds.comp measurable_snd) t
  have hVW : ∀ q, V q ∈ W := fun q => psgd_mem hne hcl hcv (metricProj_mem hne hcl hcv _) _ _ t
  set wt : Θ × D → E := fun ω => psgdHist W grad α w₀ sched ds ω t with hwt
  have hwtV : wt = V ∘ schedObs w₀ sched t := by
    funext ω
    show psgd W grad α (w₀ ω.1) (sched ω.1) (ds ω.2) t
      = psgd W grad α (metricProj W (w₀ ω.1)) (extSched fun s : Fin t => sched ω.1 s) (ds ω.2) t
    rw [metricProj_of_mem hne hcl hcv (hw₀ ω.1)]
    exact psgd_eq_extSched (sched ω.1) (ds ω.2) le_rfl
  have hwtW : ∀ ω, wt ω ∈ W := fun ω => psgd_mem hne hcl hcv (hw₀ ω.1) _ _ t
  have hwtm : Measurable wt := hwtV ▸ hVm.comp (measurable_schedObs hw₀m hsched t)
  -- the `𝓕_t`-measurable comparison point `c_t = 𝒜_t(∇𝓛_S(w_t))`
  set c : Θ × D → E := fun ω =>
    α⁻¹ • (wt ω - metricProj W (wt ω - α • empGrad grad (ds ω.2) (wt ω))) with hc
  have hcm : StronglyMeasurable[ℱ t] c := by
    refine (measurable_of_schedObs hw₀m hsched (t := t)
      (fun q => α⁻¹ • (V q - metricProj W (V q - α • empGrad grad (ds q.2) (V q)))) ?_ ?_)
      |>.stronglyMeasurable
    · exact (hVm.sub (hPm.comp (hVm.sub ((measurable_empGrad hgrad hVm
        (hds.comp measurable_snd)).const_smul α)))).const_smul _
    · funext ω
      simp only [hc, Function.comp]
      rw [hwtV]; rfl
  have hcb : ∀ ω, ‖c ω‖ ≤ G := by
    intro ω
    simp only [hc]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hα, inv_mul_le_iff₀ hα]
    have e : wt ω - metricProj W (wt ω - α • empGrad grad (ds ω.2) (wt ω))
        = metricProj W (wt ω) - metricProj W (wt ω - α • empGrad grad (ds ω.2) (wt ω)) := by
      rw [metricProj_of_mem hne hcl hcv (hwtW ω)]
    rw [e]
    refine (norm_metricProj_sub_le hne hcl hcv _ _).trans ?_
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left (norm_empGrad_le hG _ (hwtW ω)) hα.le
  have hcL : MemLp c 2 μ :=
    MemLp.of_bound (hcm.mono (ℱ.le t)).aestronglyMeasurable G (ae_of_all _ hcb)
  have hum : StronglyMeasurable u :=
    (psgdUpd_adapted hne hcl hcv hgrad α hw₀m hsched hds t).mono (ℱ.le (t + 1))
  have huL : MemLp u 2 μ := MemLp.of_bound hum.aestronglyMeasurable G
    (ae_of_all _ fun ω => norm_psgdUpd_le hne hcl hcv hG hb hα hw₀ sched ds t ω)
  -- conditional Pythagoras: `E‖u - E[u|𝓕_t]‖² ≤ E‖u - c‖²`
  have hpyth := integral_norm_add_centered (μ := μ) (ℱ.le t) (Z := fun ω => -c ω) hcL.neg
    (hcm.aestronglyMeasurable.neg) huL 1
  simp only [one_smul, one_pow, one_mul] at hpyth
  have hstep1 : ∫ ω, ‖u ω - μ[u | ℱ t] ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖u ω - c ω‖ ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ ω, ‖-c ω + μ[u | ℱ t] ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ ω, ‖u ω - c ω‖ ^ 2 ∂μ = ∫ ω, ‖-c ω + u ω‖ ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω => by simp only [neg_add_eq_sub])
    rw [e, hpyth]
    linarith
  -- pathwise: `‖u_t - c_t‖ ≤ ‖g_t - ∇𝓛_S(w_t)‖`
  set gω : Θ × D → E := fun ω => batchGrad grad (ds ω.2) (sched ω.1 t) (wt ω) with hgω
  have hJm : Measurable fun ω : Θ × D => sched ω.1 t :=
    measurable_pi_iff.2 fun l => (hsched t l).comp measurable_fst
  have hgωm : Measurable gω := measurable_batchGrad hgrad hwtm hJm (hds.comp measurable_snd)
  have hgbm : Measurable fun ω : Θ × D => empGrad grad (ds ω.2) (wt ω) :=
    measurable_empGrad hgrad hwtm (hds.comp measurable_snd)
  have hpt : ∀ ω, ‖u ω - c ω‖ ≤ ‖gω ω - empGrad grad (ds ω.2) (wt ω)‖ := by
    intro ω
    have hsucc : psgdHist W grad α w₀ sched ds ω (t + 1)
        = metricProj W (wt ω - α • gω ω) := rfl
    simp only [hu_def, psgdUpd, hc, hsucc]
    rw [← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hα, inv_mul_le_iff₀ hα]
    refine (norm_metricProj_sub_le hne hcl hcv _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have hgb : ∀ ω, ‖gω ω - empGrad grad (ds ω.2) (wt ω)‖ ≤ 2 * G := by
    intro ω
    have h1 := norm_batchGrad_le hG hb (ds ω.2) (sched ω.1 t) (hwtW ω)
    have h2 := norm_empGrad_le hG (ds ω.2) (hwtW ω)
    exact (norm_sub_le _ _).trans (by linarith)
  have hint1 : Integrable (fun ω => ‖u ω - c ω‖ ^ 2) μ :=
    ((huL.sub hcL).integrable_norm_pow (by norm_num))
  have hint2 : Integrable (fun ω => ‖gω ω - empGrad grad (ds ω.2) (wt ω)‖ ^ 2) μ := by
    refine Integrable.of_bound ((hgωm.sub hgbm).norm.pow_const 2).aestronglyMeasurable ((2 * G) ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgb ω) 2
  have hstep2 : ∫ ω, ‖u ω - c ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖gω ω - empGrad grad (ds ω.2) (wt ω)‖ ^ 2 ∂μ :=
    integral_mono hint1 hint2 fun ω => pow_le_pow_left₀ (norm_nonneg _) (hpt ω) 2
  -- the minibatch variance under uniform sampling
  set Ψ : ((E × (Fin t → Fin b → Fin N)) × (Fin b → Fin N)) × D → ℝ := fun q =>
    ‖batchGrad grad (ds q.2) q.1.2 (V (q.1.1, q.2)) - empGrad grad (ds q.2) (V (q.1.1, q.2))‖ ^ 2
    with hΨ
  have hVm' : Measurable fun q : ((E × (Fin t → Fin b → Fin N)) × (Fin b → Fin N)) × D =>
      V (q.1.1, q.2) := hVm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hΨm : Measurable Ψ :=
    ((measurable_batchGrad hgrad hVm' (measurable_snd.comp measurable_fst)
      (hds.comp measurable_snd)).sub (measurable_empGrad hgrad hVm'
        (hds.comp measurable_snd))).norm.pow_const 2
  have hΨb : ∀ q, ‖Ψ q‖ ≤ (2 * G) ^ 2 := by
    intro q
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have h1 := norm_batchGrad_le hG hb (ds q.2) q.1.2 (hVW (q.1.1, q.2))
    have h2 := norm_empGrad_le hG (ds q.2) (hVW (q.1.1, q.2))
    linarith
  have hΨ0 : ∀ q, 0 ≤ Ψ q := fun q => sq_nonneg _
  have hgΨ : (fun ω => ‖gω ω - empGrad grad (ds ω.2) (wt ω)‖ ^ 2)
      = fun ω : Θ × D => Ψ ((schedPrefix w₀ sched t ω.1, sched ω.1 t), ω.2) := by
    funext ω
    simp only [hΨ, hgω]
    rw [hwtV]; rfl
  have hpre := measurable_schedPrefix hw₀m hsched t
  have hJθ : Measurable fun θ : Θ => sched θ t :=
    measurable_pi_iff.2 fun l => hsched t l
  -- the sample-gradient variance `N⁻¹ ∑_k ‖∇ℓ(w; S_k) - ∇𝓛_S(w)‖²` at the observation
  set Var : (E × (Fin t → Fin b → Fin N)) × D → ℝ := fun q =>
    (N : ℝ)⁻¹ * ∑ k, ‖grad (V q) (ds q.2 k) - empGrad grad (ds q.2) (V q)‖ ^ 2 with hVar
  have hVarm : Measurable Var :=
    (Finset.measurable_sum _ fun k _ => ((hgrad.comp (hVm.prodMk ((measurable_pi_apply k).comp
      (hds.comp measurable_snd)))).sub (measurable_empGrad hgrad hVm
        (hds.comp measurable_snd))).norm.pow_const 2).const_mul _
  have hVarb : ∀ q, ‖(b : ℝ)⁻¹ * Var q‖ ≤ (b : ℝ)⁻¹ * (2 * G) ^ 2 := by
    intro q
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hterm : ∀ k, ‖grad (V q) (ds q.2 k) - empGrad grad (ds q.2) (V q)‖ ^ 2 ≤ (2 * G) ^ 2 := by
      intro k
      have h1 := hG (ds q.2 k) (V q) (hVW q)
      have h2 := norm_empGrad_le hG (ds q.2) (hVW q)
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
    have hV0 : 0 ≤ Var q := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have hVle : Var q ≤ (2 * G) ^ 2 := by
      calc Var q ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (2 * G) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hterm k) (by positivity)
        _ = (2 * G) ^ 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN.ne', one_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hVle (by positivity)
  have hinner : ∀ d, ∫ θ, Ψ ((schedPrefix w₀ sched t θ, sched θ t), d) ∂Q
      = ∫ θ, (b : ℝ)⁻¹ * Var (schedPrefix w₀ sched t θ, d) ∂Q := by
    intro d
    have hΨd : Measurable fun x : (E × (Fin t → Fin b → Fin N)) × (Fin b → Fin N) => Ψ (x, d) :=
      hΨm.comp (measurable_id.prodMk measurable_const)
    rw [← integral_map (hpre.prodMk hJθ).aemeasurable hΨd.aestronglyMeasurable, hlaw t,
      integral_prod _ (Integrable.of_bound hΨd.aestronglyMeasurable _
        (ae_of_all _ fun x => hΨb (x, d)))]
    have hJ : ∀ p : E × (Fin t → Fin b → Fin N),
        ∫ J, Ψ ((p, J), d) ∂unifPi b N = (b : ℝ)⁻¹ * Var (p, d) := by
      intro p
      have h := integral_batch_dev_sq (E := E) hb (fun k => grad (V (p, d)) (ds d k))
      simp only [hΨ, hVar, batchGrad, empGrad]
      exact h
    simp_rw [hJ]
    exact integral_map hpre.aemeasurable (f := fun p => (b : ℝ)⁻¹ * Var (p, d))
      ((hVarm.comp (measurable_id.prodMk measurable_const)).const_mul _).aestronglyMeasurable
  have hVint : Integrable (fun ω : Θ × D => (b : ℝ)⁻¹ * Var (schedPrefix w₀ sched t ω.1, ω.2))
      (Q.prod ρ) :=
    Integrable.of_bound ((hVarm.comp (measurable_schedObs hw₀m hsched t)).const_mul
      _).aestronglyMeasurable _ (ae_of_all _ fun ω => hVarb _)
  have hstep3 : ∫ ω, ‖gω ω - empGrad grad (ds ω.2) (wt ω)‖ ^ 2 ∂μ ≤ σ ^ 2 / b := by
    rw [hgΨ, hμ, integral_prod_symm _ (by rw [← hgΨ]; exact hint2)]
    simp_rw [hinner]
    rw [← integral_prod_symm (fun ω : Θ × D => (b : ℝ)⁻¹ * Var (schedPrefix w₀ sched t ω.1, ω.2))
      hVint]
    have hae : ∀ᵐ ω ∂(Q.prod ρ), (b : ℝ)⁻¹ * Var (schedPrefix w₀ sched t ω.1, ω.2)
        ≤ σ ^ 2 / b := by
      filter_upwards [hσ] with ω hω
      have e : Var (schedPrefix w₀ sched t ω.1, ω.2) = (N : ℝ)⁻¹ * ∑ k,
          ‖grad (wt ω) (ds ω.2 k) - empGrad grad (ds ω.2) (wt ω)‖ ^ 2 := by
        simp only [hVar]
        rw [hwtV]; rfl
      rw [e, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hω (by positivity)
    have := integral_mono_ae hVint (integrable_const (σ ^ 2 / b)) hae
    simpa using this
  exact hstep1.trans (hstep2.trans hstep3)

lemma memLp_psgdUpd [NeZero N] (μ : Measure (Θ × D)) [IsFiniteMeasure μ] (hne : W.Nonempty)
    (hcl : IsClosed W) (hcv : Convex ℝ W) {grad : E → 𝒵 → E}
    (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2) {G α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) {w₀ : Θ → E} (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    {sched : Θ → ℕ → Fin b → Fin N} (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    {ds : D → Fin N → 𝒵} (hds : Measurable ds) (t : ℕ) :
    MemLp (psgdUpd W grad α w₀ sched ds t) 2 μ :=
  MemLp.of_bound (((psgdUpd_adapted hne hcl hcv hgrad α hw₀m hsched hds t).mono
    ((schedFiltration (D := D) w₀ sched hw₀m hsched).le (t + 1))).aestronglyMeasurable) G
    (ae_of_all _ fun ω => norm_psgdUpd_le hne hcl hcv hG hb hα hw₀ sched ds t ω)

/-- `U = G` is admissible: `(E‖E[u_t|𝓕_t]‖²)^{1/2} ≤ G`. -/
lemma psgd_condMean_le [NeZero N] (μ : Measure (Θ × D)) [IsProbabilityMeasure μ]
    (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) {grad : E → 𝒵 → E}
    (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2) {G α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) {w₀ : Θ → E} (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    {sched : Θ → ℕ → Fin b → Fin N} (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    {ds : D → Fin N → 𝒵} (hds : Measurable ds) (t : ℕ) :
    √(∫ ω, ‖μ[psgdUpd W grad α w₀ sched ds t |
        schedFiltration (D := D) w₀ sched hw₀m hsched t] ω‖ ^ 2 ∂μ) ≤ G := by
  have h := integral_fluct_le_bound (schedFiltration (D := D) w₀ sched hw₀m hsched)
    (fun t => memLp_psgdUpd μ hne hcl hcv hgrad hb hα hG hw₀m hw₀ hsched hds t)
    (fun t => ae_of_all _ fun ω => norm_psgdUpd_le hne hcl hcv hG hb hα hw₀ sched ds t ω) t
  have h0 : 0 ≤ ∫ ω, ‖psgdUpd W grad α w₀ sched ds t ω - μ[psgdUpd W grad α w₀ sched ds t |
      schedFiltration (D := D) w₀ sched hw₀m hsched t] ω‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
  have hG0 : 0 ≤ G :=
    (norm_nonneg _).trans (norm_psgdUpd_le hne hcl hcv hG hb hα hw₀ sched ds t ω)
  rw [Real.sqrt_le_left hG0]
  linarith

/-- The history bound for one history (`ds` selects the dataset). -/
theorem psgd_history_le [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (hne : W.Nonempty) (hcl : IsClosed W)
    (hcv : Convex ℝ W) {grad : E → 𝒵 → E} (hgrad : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G α β σ U Dm : ℝ} (hb : 0 < b) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) (hDm : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ Dm)
    {w₀ : Θ → E} (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    {sched : Θ → ℕ → Fin b → Fin N} (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (hlaw : SchedUniform Q w₀ sched) {ds : D → Fin N → 𝒵} (hds : Measurable ds)
    (hσ : ∀ t, ∀ᵐ ω ∂(Q.prod ρ), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgdHist W grad α w₀ sched ds ω t) (ds ω.2 k)
        - empGrad grad (ds ω.2) (psgdHist W grad α w₀ sched ds ω t)‖ ^ 2 ≤ σ ^ 2)
    (hU : ∀ t, √(∫ ω, ‖(Q.prod ρ)[psgdUpd W grad α w₀ sched ds t |
        schedFiltration (D := D) w₀ sched hw₀m hsched t] ω‖ ^ 2 ∂(Q.prod ρ)) ≤ U) (T : ℕ) :
    ∫ ω, histMin β (psgdHist W grad α w₀ sched ds ω) T ∂(Q.prod ρ)
      ≤ min (β * Dm ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)))
          (α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
              / (1 - β)
            + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (σ ^ 2 / b))) ^ 2) := by
  set ℱ := schedFiltration (D := D) w₀ sched hw₀m hsched
  have hon : ∀ ω, psgdHist W grad α w₀ sched ds ω
      = online (w₀ ω.1) (fun _ => α) (fun t => psgdUpd W grad α w₀ sched ds t ω) := fun ω =>
    (online_psgdUpd hα.ne' (psgdHist W grad α w₀ sched ds ω)).symm
  refine le_min ?_ ?_
  · have := integral_mono_of_nonneg
      (ae_of_all _ fun ω => histMin_nonneg hβ0.le hβ1.le (psgdHist W grad α w₀ sched ds ω) T)
      (integrable_const (β * Dm ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))) (μ := Q.prod ρ))
      (ae_of_all _ fun ω => histMin_le_domain hβ0.le hβ1.le _ T fun i _ j _ =>
        hDm _ (psgd_mem hne hcl hcv (hw₀ ω.1) _ _ i) _ (psgd_mem hne hcl hcv (hw₀ ω.1) _ _ j))
    simpa using this
  · simp_rw [hon]
    exact history_constant_of_variance ℱ hβ0 hβ1 hα.le (fun ω => w₀ ω.1)
      (fun t => psgdUpd_adapted hne hcl hcv hgrad α hw₀m hsched hds t)
      (fun t => ae_of_all _ fun ω => norm_psgdUpd_le hne hcl hcv hG hb hα hw₀ sched ds t ω)
      (fun t => psgd_update_variance Q ρ hne hcl hcv hgrad hb hα hG hw₀m hw₀ hsched hlaw hds t
        (hσ t))
      hU T

end Model

/-! ### the historical-potential bound in the proof of D.8 on the coupled space -/

section Final

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] {N b : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace Θ] in
lemma measurable_replaceSel (i : Fin N) :
    Measurable fun d : (Fin N → 𝒵) × (Fin N → 𝒵) => Function.update d.1 i (d.2 i) :=
  measurable_update'.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- **`thm:explicit_signed_gap`, history bound the historical-potential bound in the proof of D.8**:
`max{E c_T, E c_{T,i}} ≤ min{βD²(1-β^{2T})/(2(1+β)),
  α²β/2 (U√((1-β^T)(1+β^{T+1}) - 2T(1-β)β^T)/(1-β) + ((1-β^T)(1-β^{T+1})/(1-β²) min{G², σ²/b₀})^{1/2})²}`.

Replace-one coupling `Q ⊗ (P^N ⊗ P^N)`; projected minibatch SGD on a closed convex nonempty `W`
of diameter `D`, data-independent initialization `w₀ θ ∈ W`, constant `α > 0`, batch size
`b₀ ≥ 1`, independent uniform sampling with replacement (`SchedUniform`); `‖∇ℓ(w;z)‖ ≤ G` on
`W`; the conditional variance of an individual sample gradient under uniform sampling from the
dataset is at most `σ²` in both histories, i.e. `N⁻¹ ∑_k ‖∇ℓ(w_t; S_k) - ∇𝓛_S(w_t)‖² ≤ σ²` a.s.
for every `t` (and the same with `S_i`, `w_{t,i}`); `U` bounds the `L²` norm of the conditional
mean update `E[u_t|𝓕_t]` in both histories, `𝓕_t = σ(w₀, J_0, …, J_{t-1}, S, Z')`
(`U = G` is admissible, `psgd_condMean_le`). `c_T = histMin β w T`, `c_{T,i} = histMin β w_i T`. -/
theorem signed_gap_history [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G α β D σ U : ℝ} (hb : 0 < b) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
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
    (hU : ∀ t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched (fun d => d.1) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (hUi : ∀ (i : Fin N) t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched
        (fun d => Function.update d.1 i (d.2 i)) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (T : ℕ) (i : Fin N) :
    max (∫ ω, histMin β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T ∂(coupled Q P N))
        (∫ ω, histMin β (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω)) T ∂(coupled Q P N))
      ≤ min (β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)))
          (α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
              / (1 - β)
            + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (σ ^ 2 / b))) ^ 2) :=
  max_le
    (psgd_history_le Q _ hne hcl hcv hgradm hb hα hβ0 hβ1 hG hD hw₀m hw₀ hsched hlaw
      measurable_fst hσ hU T)
    (psgd_history_le Q _ hne hcl hcv hgradm hb hα hβ0 hβ1 hG hD hw₀m hw₀ hsched hlaw
      (measurable_replaceSel i) (hσi i) (hUi i) T)

end Final

end

end EMA
