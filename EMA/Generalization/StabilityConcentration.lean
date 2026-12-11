/-
Final unconditional high-probability clauses of Theorem D.6 of the EMA paper.
The cited external Corollary 6 is proved in External/NguyenCung2026/Corollary6.lean.
-/
import External.NguyenCung2026.Corollary6
import EMA.Generalization.ExposureHighProbability

namespace EMA

open MeasureTheory Finset Filter

noncomputable section

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ}

/-! ### `thm:independent_exposure_bound`, high-probability clauses (unconditional) -/

open scoped RealInnerProductSpace in
/-- `eq:exposure_joint_bound` of `thm:independent_exposure_bound`, unconditionally: step (a) is
`stabilityConcentration_holds`. Setting and hypotheses exactly as in
`exposure_joint_bound_of_concentration`. -/
theorem exposure_joint_bound [NeZero N] {n : ℕ} {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (out : Θ → (Fin N → 𝒵) → E) (hout : Measurable (Function.uncurry out))
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable (Function.uncurry ℓ)) {K : Set E}
    (hK : ∀ θ S, out θ S ∈ K) {A B : ℝ} (hA : 0 ≤ A)
    (hℓB : ∀ z, ∀ w ∈ K, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ v ∈ K, |ℓ w z - ℓ v z| ≤ A * ‖w - v‖)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) (J : Θ → Fin n → Fin N) (hJm : Measurable J)
    (hJ : Q.map J = unifPi n N)
    (hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ exposureVec a (J θ) i)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (out p.1 p.2) - empRisk ℓ p.2 (out p.1 p.2)|
        ≤ 84 * A * pDelta δ * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} :=
  exposure_joint_bound_of_concentration Q P (stabilityConcentration_holds P) out hout ℓ hℓm hK hA
    hℓB hLip a ha J hJm hJ hstab hδ0 hδ1 hη0 hη1

open scoped RealInnerProductSpace in
/-- `eq:explicit_minibatch_generalization` and `eq:explicit_minibatch_rate` of
`thm:independent_exposure_bound`, unconditionally (projected minibatch SGD with independent
uniform sampling with replacement). Setting and hypotheses exactly as in
`explicit_minibatch_rate_of_concentration`. -/
theorem explicit_minibatch_rate [NeZero N] {Θ : Type*} [MeasurableSpace Θ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} {b : ℕ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ)
    (hunif : Q.map (fun θ => batchOrder (T := T) (sched θ)) = unifPi (T * b) N)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 168 * A * α * G * pDelta δ
            * √((∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) ^ 2 / N ^ 2
              + cEta N η ^ 2 * (∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k ^ 2) / (N * b))
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} ∧
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 336 * A * G * pDelta δ / lam
            * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * (1 + √(Real.log (1 / η))) ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} :=
  explicit_minibatch_rate_of_concentration Q P (stabilityConcentration_holds P) hne hcl hcv grad
    hgradm hb hlam hlamL hα hαL hβ0 hβ1 hG hLipg hmono w₀ hw₀m hw₀ sched hsched ℓ hℓm hℓB hA hLip
    T hunif hδ0 hδ1 hη0 hη1

end

end EMA
