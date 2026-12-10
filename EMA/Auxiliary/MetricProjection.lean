/-
Metric projection `Π_W` onto a nonempty closed convex subset of a real Hilbert space (used by
projected minibatch SGD in `thm:independent_exposure_bound` and `thm:explicit_signed_gap`).

* `metricProj W x` : a nearest point of `W` to `x` (Mathlib's existence theorem
  `exists_norm_eq_iInf_of_complete_convex`; the nearest point is unique, but uniqueness is not
  needed below).
* `metricProj_mem`, `metricProj_inner` (variational inequality), `metricProj_of_mem`
  (`Π_W x = x` on `W`), `norm_metricProj_sub_le` (nonexpansiveness).
-/
import Mathlib

namespace EMA

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- The metric projection onto `W`: a point of `W` at minimal distance from `x`. -/
def metricProj (W : Set E) (x : E) : E :=
  if h : ∃ v ∈ W, ‖x - v‖ = ⨅ w : W, ‖x - w‖ then h.choose else x

variable [CompleteSpace E] {W : Set E}

lemma metricProj_spec (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) (x : E) :
    metricProj W x ∈ W ∧ ‖x - metricProj W x‖ = ⨅ w : W, ‖x - w‖ := by
  have h := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x
  unfold metricProj
  rw [dif_pos h]
  exact h.choose_spec

lemma metricProj_mem (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) (x : E) :
    metricProj W x ∈ W := (metricProj_spec hne hcl hcv x).1

/-- Variational inequality `⟪x - Π x, z - Π x⟫ ≤ 0` for `z ∈ W`. -/
lemma metricProj_inner (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) (x : E) :
    ∀ z ∈ W, ⟪x - metricProj W x, z - metricProj W x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hcv (metricProj_spec hne hcl hcv x).1).1
    (metricProj_spec hne hcl hcv x).2

lemma metricProj_of_mem (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) {x : E}
    (hx : x ∈ W) : metricProj W x = x := by
  have h := metricProj_inner hne hcl hcv x x hx
  rw [real_inner_self_eq_norm_sq] at h
  have : ‖x - metricProj W x‖ = 0 := by nlinarith [norm_nonneg (x - metricProj W x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- Nonexpansiveness `‖Π x - Π y‖ ≤ ‖x - y‖`. -/
lemma norm_metricProj_sub_le (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (x y : E) : ‖metricProj W x - metricProj W y‖ ≤ ‖x - y‖ := by
  set p := metricProj W x
  set q := metricProj W y
  have h1 := metricProj_inner hne hcl hcv x q (metricProj_mem hne hcl hcv y)
  have h2 := metricProj_inner hne hcl hcv y p (metricProj_mem hne hcl hcv x)
  have key : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    have e : ⟪x - p, q - p⟫ + ⟪y - q, p - q⟫ = ‖p - q‖ ^ 2 - ⟪x - y, p - q⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have : q - p = -(p - q) := by abel
      rw [this, inner_neg_right]
      simp only [inner_sub_left]
      ring
    linarith
  have hcs : ⟪x - y, p - q⟫ ≤ ‖x - y‖ * ‖p - q‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (p - q)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

lemma lipschitzWith_metricProj (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W) :
    LipschitzWith 1 (metricProj W) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_metricProj_sub_le hne hcl hcv x y

end

end EMA
