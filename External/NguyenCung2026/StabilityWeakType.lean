/-
The weighted operator `T_Ω` of Section 4.1 of `nguyencung2026algorithmic` (real-valued case),
its `L²` contraction (Lemma 3, in Chebyshev form) and its weak type `(1,1)` estimate (Lemma 5).

For a nonnegative sensitivity matrix `γ` with zero diagonal (only `i ≠ j` is used),
`‖Ω‖_F = frob γ = (∑_{i ≠ j} γ_{ij}²)^{1/2}`, the pair weights are `θ_{ij} = γ_{ij}²/‖Ω‖_F²` and
`(T_Ω f)(s, s', i, j) = ‖Ω‖_F / γ_{ij} · (R_{ij} f)(s, s')`. The probability `P̂` on
`P^N ⊗ P^N ⊗ θ` is represented by the finite mixture
`distF γ f t = ∑_{i ≠ j} θ_{ij} (P^N ⊗ P^N){|T_{ij} f| > t} = P̂{|T_Ω f| > t}`.

* `distF_le_sq` : `P̂{|T_Ω g| > t} ≤ E g² / t²` (Chebyshev + Lemma 3);
* `distF_weak` : Lemma 5, `P̂{|T_Ω f| > t} ≤ 5 E|f| / t`, via the variational decomposition
  `f = ψ + 𝓛 u` of Lemma 4 and the support estimate at the four replacement samples.
-/
import External.NguyenCung2026.StabilityRiesz
import External.NguyenCung2026.VariationalDecomposition

namespace EMA

open MeasureTheory Finset Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}

/-- Frobenius norm of the off-diagonal part of `γ`. -/
def frob (γ : Fin N → Fin N → ℝ) : ℝ := √(∑ i, ∑ j ∈ univ.erase i, γ i j ^ 2)

/-- Pair weights `θ_{ij} = γ_{ij}² / ‖Ω‖_F²`. -/
def wθ (γ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ := γ i j ^ 2 / frob γ ^ 2

lemma frob_nonneg (γ : Fin N → Fin N → ℝ) : 0 ≤ frob γ := Real.sqrt_nonneg _

lemma frob_sq (γ : Fin N → Fin N → ℝ) : frob γ ^ 2 = ∑ i, ∑ j ∈ univ.erase i, γ i j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma wθ_nonneg (γ : Fin N → Fin N → ℝ) (i j : Fin N) : 0 ≤ wθ γ i j := by
  unfold wθ; positivity

lemma sum_wθ {γ : Fin N → Fin N → ℝ} (hω : 0 < frob γ) :
    ∑ i, ∑ j ∈ univ.erase i, wθ γ i j = 1 := by
  simp only [wθ, ← sum_div]
  rw [← frob_sq, div_self (by positivity)]

lemma sum_erase_eq_ite {M : Type*} [AddCommMonoid M] (i : Fin N) (a : Fin N → M) :
    ∑ j ∈ univ.erase i, a j = ∑ j, if i = j then 0 else a j := by
  rw [← filter_ne' univ i, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Chebyshev: `μ{|g| > t} ≤ E g² / t²`. -/
lemma measureReal_lt_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : MemLp g 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {x | t < |g x|} ≤ (∫ x, g x ^ 2 ∂μ) / t ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => g x ^ 2)
    (Eventually.of_forall fun x => sq_nonneg (g x)) hg.integrable_sq (t ^ 2)
  have hsub : {x | t < |g x|} ⊆ {x | t ^ 2 ≤ g x ^ 2} := fun x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [← sq_abs (g x)]; nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc μ.real {x | t < |g x|} * t ^ 2 ≤ μ.real {x | t ^ 2 ≤ g x ^ 2} * t ^ 2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg _)
    _ ≤ ∫ x, g x ^ 2 ∂μ := by linarith [h]

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

/-- `T_{ij} f = ‖Ω‖_F / γ_{ij} · R_{ij} f`. -/
def tOp (γ : Fin N → Fin N → ℝ) (i j : Fin N) (f : (Fin N → 𝒵) → ℝ)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) : ℝ :=
  frob γ / γ i j * rieszOp P i j f x

/-- The distribution function of `T_Ω f` under `P̂`. -/
def distF (γ : Fin N → Fin N → ℝ) (f : (Fin N → 𝒵) → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i,
    wθ γ i j * ((dataLaw P N).prod (dataLaw P N)).real {x | t < |tOp P γ i j f x|}

lemma distF_nonneg (γ : Fin N → Fin N → ℝ) (f : (Fin N → 𝒵) → ℝ) (t : ℝ) :
    0 ≤ distF P γ f t :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (wθ_nonneg γ i j) measureReal_nonneg

lemma distF_le_one {γ : Fin N → Fin N → ℝ} (hω : 0 < frob γ) (f : (Fin N → 𝒵) → ℝ) (t : ℝ) :
    distF P γ f t ≤ 1 := by
  rw [← sum_wθ hω]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have : ((dataLaw P N).prod (dataLaw P N)).real {x | t < |tOp P γ i j f x|} ≤ 1 := by
    calc _ ≤ ((dataLaw P N).prod (dataLaw P N)).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  calc wθ γ i j * _ ≤ wθ γ i j * 1 := mul_le_mul_of_nonneg_left this (wθ_nonneg γ i j)
    _ = wθ γ i j := mul_one _

/-- Lemma 3 in Chebyshev form: `P̂{|T_Ω g| > t} ≤ E g² / t²`. -/
theorem distF_le_sq {γ : Fin N → Fin N → ℝ} (hω : 0 < frob γ) {g : (Fin N → 𝒵) → ℝ}
    (hg : MemLp g 2 (dataLaw P N)) {t : ℝ} (ht : 0 < t) :
    distF P γ g t ≤ (∫ s, g s ^ 2 ∂(dataLaw P N)) / t ^ 2 := by
  set ν2 := (dataLaw P N).prod (dataLaw P N)
  have hterm : ∀ i j, wθ γ i j * ν2.real {x | t < |tOp P γ i j g x|}
      ≤ (if γ i j = 0 then 0 else 1) * ((∫ x, rieszOp P i j g x ^ 2 ∂ν2) / t ^ 2) := by
    intro i j
    by_cases h0 : γ i j = 0
    · simp [wθ, h0]
    · have hm : MemLp (tOp P γ i j g) 2 ν2 := (memLp_rieszOp P hg i j).const_mul _
      have h1 := measureReal_lt_abs_le hm ht
      have e : ∫ x, tOp P γ i j g x ^ 2 ∂ν2
          = (frob γ / γ i j) ^ 2 * ∫ x, rieszOp P i j g x ^ 2 ∂ν2 := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [tOp]; ring)
      rw [e] at h1
      rw [if_neg h0, one_mul]
      calc wθ γ i j * ν2.real {x | t < |tOp P γ i j g x|}
          ≤ wθ γ i j * ((frob γ / γ i j) ^ 2 * (∫ x, rieszOp P i j g x ^ 2 ∂ν2) / t ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (wθ_nonneg γ i j)
        _ = (∫ x, rieszOp P i j g x ^ 2 ∂ν2) / t ^ 2 := by
            unfold wθ; field_simp
  have hsum := sum_integral_rieszOp_sq_le P hg (fun i j => if γ i j = 0 then 0 else 1)
    (fun i j => by split_ifs <;> norm_num)
  calc distF P γ g t ≤ ∑ i, ∑ j ∈ univ.erase i,
        (if γ i j = 0 then 0 else 1) * ((∫ x, rieszOp P i j g x ^ 2 ∂ν2) / t ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = (∑ i, ∑ j, (if i = j then 0 else
          (if γ i j = 0 then 0 else 1) * ∫ x, rieszOp P i j g x ^ 2 ∂ν2)) / t ^ 2 := by
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_erase_eq_ite, sum_div]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ ≤ (∫ s, g s ^ 2 ∂(dataLaw P N)) / t ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)

/-! ### Linearity and the weak type estimate -/

lemma lapInv_add_ae {F G : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N))
    (hG : MemLp G 2 (dataLaw P N)) :
    lapInv P (fun s => F s + G s) =ᵐ[dataLaw P N] fun s => lapInv P F s + lapInv P G s := by
  have h : ∀ᵐ s ∂(dataLaw P N), ∀ J ∈ (univ : Finset (Finset (Fin N))),
      interaction P J (fun s => F s + G s) s = interaction P J F s + interaction P J G s :=
    (eventually_all_finset _).2 fun J _ =>
      interaction_add_ae P (hF.integrable (by norm_num)) (hG.integrable (by norm_num)) J
  filter_upwards [h] with s hs
  simp only [lapInv]
  rw [sum_congr rfl fun J hJ => by rw [hs J hJ], ← sum_add_distrib]
  exact sum_congr rfl fun J _ => smul_add _ _ _

lemma jointDiff_congr_ae {F G : (Fin N → 𝒵) → ℝ} (h : F =ᵐ[dataLaw P N] G) (I : Finset (Fin N)) :
    jointDiff I F =ᵐ[(dataLaw P N).prod (dataLaw P N)] jointDiff I G := by
  have h' : ∀ᵐ x ∂((dataLaw P N).prod (dataLaw P N)), ∀ K ∈ I.powerset,
      F (pw K x.2 x.1) = G (pw K x.2 x.1) :=
    (eventually_all_finset _).2 fun K _ => comp_pw_ae P h K
  filter_upwards [h'] with x hx
  simp only [jointDiff]
  exact sum_congr rfl fun K hK => by rw [hx K hK]

omit [MeasurableSpace 𝒵] in
lemma jointDiff_add (I : Finset (Fin N)) (F G : (Fin N → 𝒵) → ℝ)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) :
    jointDiff I (fun s => F s + G s) x = jointDiff I F x + jointDiff I G x := by
  simp only [jointDiff, smul_add, sum_add_distrib]

omit [MeasurableSpace 𝒵] in
lemma jointDiff_sub_const {I : Finset (Fin N)} (hI : I.Nonempty) (F : (Fin N → 𝒵) → ℝ) (c : ℝ)
    (x : (Fin N → 𝒵) × (Fin N → 𝒵)) :
    jointDiff I (fun s => F s - c) x = jointDiff I F x := by
  simp only [jointDiff, smul_sub, sum_sub_distrib]
  have h := Finset.sum_powerset_neg_one_pow_card (x := I)
  have h' : ∑ m ∈ I.powerset, (-1 : ℝ) ^ m.card = 0 := by
    rw [if_neg (Finset.nonempty_iff_ne_empty.mp hI)] at h; exact_mod_cast h
  rw [← sum_smul, h', zero_smul, sub_zero]

lemma rieszOp_add_ae {F G : (Fin N → 𝒵) → ℝ} (hF : MemLp F 2 (dataLaw P N))
    (hG : MemLp G 2 (dataLaw P N)) (i j : Fin N) :
    rieszOp P i j (fun s => F s + G s) =ᵐ[(dataLaw P N).prod (dataLaw P N)]
      fun x => rieszOp P i j F x + rieszOp P i j G x := by
  filter_upwards [jointDiff_congr_ae P (lapInv_add_ae P hF hG) {i, j}] with x hx
  simp only [rieszOp]
  rw [hx, jointDiff_add, mul_add]

/-- `T_{ij} (ψ + 𝓛 u) = T_{ij} ψ + ‖Ω‖/(2γ_{ij}) ∂_i∂_j u` a.e. -/
lemma rieszOp_lap_ae {ψ u : (Fin N → 𝒵) → ℝ} (hψ : MemLp ψ 2 (dataLaw P N))
    (hu : MemLp u 2 (dataLaw P N)) (i j : Fin N) :
    rieszOp P i j (fun s => ψ s + lap P u s) =ᵐ[(dataLaw P N).prod (dataLaw P N)]
      fun x => rieszOp P i j ψ x + (1 / 2 : ℝ) * jointDiff {i, j} u x := by
  have h1 := rieszOp_add_ae P hψ (memLp_lap P hu) i j
  have h2 := jointDiff_congr_ae P (lapInv_lap P hu) {i, j}
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  simp only [rieszOp]
  rw [hx2, jointDiff_sub_const (insert_nonempty i {j})]

/-- **Lemma 5** (weak type `(1,1)`): `P̂{|T_Ω f| > t} ≤ 5 E|f| / t`. -/
theorem distF_weak {γ : Fin N → Fin N → ℝ} (hω : 0 < frob γ) {f : (Fin N → 𝒵) → ℝ}
    (hf : MemLp f 2 (dataLaw P N)) {t : ℝ} (ht : 0 < t) :
    distF P γ f t ≤ 5 * (∫ s, |f s| ∂(dataLaw P N)) / t := by
  set ν := dataLaw P N with hν
  set ν2 := ν.prod ν with hν2
  set m := ∫ s, |f s| ∂ν with hm
  by_cases htm : t ≤ m
  · calc distF P γ f t ≤ 1 := distF_le_one P hω f t
      _ ≤ 5 * m / t := by rw [le_div_iff₀ ht]; linarith
  push_neg at htm
  obtain ⟨u, hu_sm, hum, hmeas, hpsi⟩ := variational_decomposition P hf htm
  set ψ : (Fin N → 𝒵) → ℝ := fun s => f s - lap P u s with hψ
  have hψm : MemLp ψ 2 ν := hf.sub (memLp_lap P hum)
  have hfeq : f = fun s => ψ s + lap P u s := by funext s; simp only [hψ]; ring
  have hS : MeasurableSet {s | u s ≠ 0} :=
    (hu_sm.measurable (measurableSet_singleton 0)).compl
  have hU : ν.real {s | u s ≠ 0} ≤ m / t := by
    rw [le_div_iff₀ ht]; linarith [mul_comm t (ν.real {s | u s ≠ 0})]
  -- one pair
  have hpair : ∀ i, ∀ j ∈ univ.erase i, ν2.real {x | t < |tOp P γ i j f x|}
      ≤ ν2.real {x | t < |tOp P γ i j ψ x|} + 4 * ν.real {s | u s ≠ 0} := by
    intro i j hj
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    have hae := rieszOp_lap_ae P hψm hum i j
    rw [← hfeq] at hae
    set U : Set ((Fin N → 𝒵) × (Fin N → 𝒵)) :=
      ⋃ K ∈ ({i, j} : Finset (Fin N)).powerset, {x | u (pw K x.2 x.1) ≠ 0} with hUdef
    have hsub : {x | t < |tOp P γ i j f x|} ≤ᵐ[ν2] ({x | t < |tOp P γ i j ψ x|} ∪ U : Set _) := by
      filter_upwards [hae] with x hx
      intro hxt
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · left
        have hzero : jointDiff {i, j} u x = 0 := by
          simp only [hUdef, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hxU
          simp only [jointDiff]
          exact sum_eq_zero fun K hK => by rw [hxU K hK, smul_zero]
        have : tOp P γ i j f x = tOp P γ i j ψ x := by
          simp only [tOp]; rw [hx, hzero, mul_zero, add_zero]
        simpa [this] using hxt
    have h1 : ν2.real {x | t < |tOp P γ i j f x|} ≤ ν2.real ({x | t < |tOp P γ i j ψ x|} ∪ U) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    have h2 : ν2.real U ≤ ∑ K ∈ ({i, j} : Finset (Fin N)).powerset,
        ν2.real {x | u (pw K x.2 x.1) ≠ 0} := measureReal_biUnion_finset_le _ _
    have h3 : ∀ K : Finset (Fin N), ν2.real {x | u (pw K x.2 x.1) ≠ 0} = ν.real {s | u s ≠ 0} := by
      intro K
      have := (mp_pw P K).measureReal_preimage hS.nullMeasurableSet
      exact this
    simp only [h3, sum_const, card_powerset, card_pair hij, nsmul_eq_mul] at h2
    have h4 := measureReal_union_le (μ := ν2) {x | t < |tOp P γ i j ψ x|} U
    norm_num at h2
    linarith
  have hψd := distF_le_sq P hω hψm ht
  calc distF P γ f t
      ≤ ∑ i, ∑ j ∈ univ.erase i, wθ γ i j *
          (ν2.real {x | t < |tOp P γ i j ψ x|} + 4 * ν.real {s | u s ≠ 0}) :=
        sum_le_sum fun i _ => sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hpair i j hj) (wθ_nonneg γ i j)
    _ = distF P γ ψ t + 4 * ν.real {s | u s ≠ 0} * ∑ i, ∑ j ∈ univ.erase i, wθ γ i j := by
        simp only [distF, mul_add, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = distF P γ ψ t + 4 * ν.real {s | u s ≠ 0} := by rw [sum_wθ hω, mul_one]
    _ ≤ (t * m) / t ^ 2 + 4 * (m / t) := by
        refine add_le_add (hψd.trans ?_) (by linarith)
        exact div_le_div_of_nonneg_right hpsi (by positivity)
    _ = 5 * m / t := by field_simp; ring

end

end EMA
