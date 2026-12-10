/-
A concrete probability space used to build sharpness witnesses: `ℝ^n` with the product of
standard Gaussian laws. Coordinates `ω ↦ ω k` are i.i.d. `N(0,1)`.

* `gaussProd n` : the product measure, a probability measure.
* `integral_coord`, `integral_coord_mul` : `E ε_k = 0`, `E ε_k ε_l = 1_{k=l}`.
* `gLin a ω = ∑_k a_k ε_k` : finite linear combinations, with `E gLin a = 0` and
  `E[gLin a · gLin b] = ∑_k a_k b_k` (`integral_gLin`, `integral_gLin_mul`).

This is an auxiliary example space; it is used only to exhibit witnesses for existential
(sharpness) claims, never to verify a general measure-theoretic statement.
-/
import Mathlib

namespace EMA

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section

/-- Product of standard Gaussian laws on `ℝ^n`. -/
def gaussProd (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (gaussProd n) := by
  unfold gaussProd; infer_instance

lemma memLp_coord {n : ℕ} (k : Fin n) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : Fin n → ℝ => ω k) p (gaussProd n) :=
  (memLp_id_gaussianReal' p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k)

lemma integral_coord {n : ℕ} (k : Fin n) : ∫ ω, ω k ∂gaussProd n = 0 := by
  unfold gaussProd
  rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (f := fun x : ℝ => x)
    aestronglyMeasurable_id]
  exact integral_id_gaussianReal

lemma integral_coord_sq {n : ℕ} (k : Fin n) : ∫ ω, ω k ^ 2 ∂gaussProd n = 1 := by
  unfold gaussProd
  rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
    (by fun_prop)]
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    (by simp)
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

lemma integral_coord_mul {n : ℕ} (k l : Fin n) :
    ∫ ω, ω k * ω l ∂gaussProd n = if k = l then 1 else 0 := by
  split_ifs with hkl
  · subst hkl
    simp_rw [← sq]
    exact integral_coord_sq k
  · have hind := (iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => aemeasurable_id)).indepFun hkl
    have := hind.integral_mul_eq_mul_integral
      ((memLp_coord k 1 (by simp)).aestronglyMeasurable)
      ((memLp_coord l 1 (by simp)).aestronglyMeasurable)
    simp only [Pi.mul_apply] at this
    rw [show gaussProd n = Measure.pi fun _ => gaussianReal 0 1 from rfl, this]
    have h1 := integral_coord (n := n) k
    unfold gaussProd at h1
    rw [h1, zero_mul]

/-- Finite linear combination `∑_k a_k ε_k` of the Gaussian coordinates. -/
def gLin {n : ℕ} (a : Fin n → ℝ) (ω : Fin n → ℝ) : ℝ := ∑ k, a k * ω k

lemma memLp_gLin {n : ℕ} (a : Fin n → ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (gLin a) p (gaussProd n) := by
  unfold gLin
  exact memLp_finsetSum _ fun k _ => (memLp_coord k p hp).const_mul (a k)

lemma integral_gLin {n : ℕ} (a : Fin n → ℝ) : ∫ ω, gLin a ω ∂gaussProd n = 0 := by
  unfold gLin
  rw [integral_finsetSum _ fun k _ => ((memLp_coord k 1 (by simp)).integrable le_rfl).const_mul _]
  simp [integral_const_mul, integral_coord]

lemma integral_gLin_mul {n : ℕ} (a b : Fin n → ℝ) :
    ∫ ω, gLin a ω * gLin b ω ∂gaussProd n = ∑ k, a k * b k := by
  have hint : ∀ k l : Fin n, Integrable (fun ω : Fin n → ℝ => a k * b l * (ω k * ω l))
      (gaussProd n) := by
    intro k l
    refine Integrable.const_mul ?_ _
    exact (memLp_coord k 2 (by simp)).integrable_mul (memLp_coord l 2 (by simp))
  have hexp : (fun ω => gLin a ω * gLin b ω) =
      fun ω => ∑ k, ∑ l, a k * b l * (ω k * ω l) := by
    funext ω
    simp only [gLin, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hexp, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hint k l]
  simp [integral_const_mul, integral_coord_mul]

end

end EMA
