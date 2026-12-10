/-
First-order Taylor remainder with a Lipschitz derivative (the FTC estimate in the proof of
`thm:predictive_memory`):

if `f` has derivative `J z` within `S` at every `z ∈ S`, `‖J a - J b‖ ≤ M ‖a - b‖` on `S`, and
the segment `[x, y] ⊆ S`, then `‖f y - f x - J x (y - x)‖ ≤ M/2 ‖y - x‖²`.

The proof uses Mathlib's fencing theorem `image_norm_le_of_norm_deriv_right_le_deriv_boundary`
for `g(s) = f(x + s(y-x)) - f x - s J x (y-x)` on `[0,1]` with the barrier `B(s) = M s²‖y-x‖²/2`
(equivalent to the paper's `∫₀¹ s ds = 1/2`).
-/
import Mathlib

namespace EMA

open Set

noncomputable section

theorem taylor_remainder_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {J : E → E →L[ℝ] F} {S : Set E}
    {M : ℝ} (hf : ∀ z ∈ S, HasFDerivWithinAt f (J z) S z)
    (hJ : ∀ a ∈ S, ∀ b ∈ S, ‖J a - J b‖ ≤ M * ‖a - b‖) {x y : E}
    (hseg : segment ℝ x y ⊆ S) :
    ‖f y - f x - J x (y - x)‖ ≤ M / 2 * ‖y - x‖ ^ 2 := by
  set p : ℝ → E := fun s => x + s • (y - x) with hp
  have hpS : MapsTo p (Icc 0 1) S := by
    intro s hs
    apply hseg
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  have hx : x ∈ S := hpS ⟨le_rfl, zero_le_one⟩ |>.out |> fun h => by simpa [p] using h
  have hpd : ∀ s, HasDerivAt p (y - x) s := by
    intro s
    have := ((hasDerivAt_id s).smul_const (y - x)).const_add x
    simpa [p] using this
  set g : ℝ → F := fun s => f (p s) - f x - s • J x (y - x) with hg
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (J (p s) (y - x) - J x (y - x)) (Icc 0 1) s := by
    intro s hs
    have h1 : HasDerivWithinAt (f ∘ p) (J (p s) (y - x)) (Icc 0 1) s :=
      (hf (p s) (hpS hs)).comp_hasDerivWithinAt s (hpd s).hasDerivWithinAt hpS
    have h2 := ((hasDerivAt_id s).smul_const (J x (y - x))).hasDerivWithinAt (s := Icc 0 1)
    have := (h1.sub_const (f x)).sub h2
    convert this using 1
    · funext s; simp [g]
    · simp
  set B : ℝ → ℝ := fun s => M / 2 * s ^ 2 * ‖y - x‖ ^ 2 with hB
  have hBd : ∀ s, HasDerivAt B (M * s * ‖y - x‖ ^ 2) s := by
    intro s
    have := ((hasDerivAt_pow 2 s).const_mul (M / 2)).mul_const (‖y - x‖ ^ 2)
    convert this using 1
    push_cast; ring
  have hcont : ContinuousOn g (Icc 0 1) := fun s hs => (hgd s hs).continuousWithinAt
  have hderiv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g (J (p s) (y - x) - J x (y - x)) (Ici s) s := fun s hs =>
    (hgd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have h0 : ‖g 0‖ ≤ B 0 := by simp [g, p, B]
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖J (p s) (y - x) - J x (y - x)‖ ≤ M * s * ‖y - x‖ ^ 2 := by
    intro s hs
    rw [← _root_.sub_apply]
    calc ‖(J (p s) - J x) (y - x)‖ ≤ ‖J (p s) - J x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖p s - x‖ * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hJ _ (hpS (Ico_subset_Icc_self hs)) _ hx) (norm_nonneg _)
      _ = M * s * ‖y - x‖ ^ 2 := by
          simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hderiv h0 hBd hbound
    (right_mem_Icc.mpr zero_le_one)
  simpa [g, p, B] using this

end

end EMA
