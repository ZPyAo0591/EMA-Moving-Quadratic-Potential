/-
First-order characterisations of strong convexity and smoothness on a convex set.

* `strongConvexOn_firstOrder` : if `g` is `μ`-strongly convex on `S` (Mathlib's `StrongConvexOn`,
  modulus `μ/2 r²`) and has derivative `J` within `S` at `q ∈ S`, then
  `μ/2 ‖p - q‖² ≤ g p - g q - J (p - q)` for every `p ∈ S`.
* `firstOrder_of_strongConvex_smooth` : adding an `H`-Lipschitz derivative on `S` gives the
  two-sided first-order sandwich used in `thm:historical_learning`.
-/
import EMA.Auxiliary.Taylor

namespace EMA

open Set Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem strongConvexOn_firstOrder {S : Set F} {μ : ℝ} {g : F → ℝ} (hg : StrongConvexOn S μ g)
    {J : F →L[ℝ] ℝ} {q : F} (hq : q ∈ S) (hJ : HasFDerivWithinAt g J S q) {p : F} (hp : p ∈ S) :
    μ / 2 * ‖p - q‖ ^ 2 ≤ g p - g q - J (p - q) := by
  set γ : ℝ → F := fun s => q + s • (p - q) with hγdef
  have hγS : MapsTo γ (Icc 0 1) S := fun s hs => hg.1.add_smul_sub_mem hq hp hs
  have hγ : HasDerivWithinAt γ (p - q) (Icc 0 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (p - q)).const_add q
    simpa [hγdef] using this.hasDerivWithinAt
  have hγ0 : γ 0 = q := by simp [hγdef]
  have hcomp : HasDerivWithinAt (g ∘ γ) (J (p - q)) (Icc 0 1) 0 := by
    rw [← hγ0] at hJ
    exact hJ.comp_hasDerivWithinAt 0 hγ hγS
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hcomp
  rw [Icc_sdiff_left] at hslope
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
  set K := g p - g q with hK
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1,
      slope (g ∘ γ) 0 s ≤ K - (1 - s) * (μ / 2 * ‖p - q‖ ^ 2) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hconv := hg.2 hq hp (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs0.le
      (show 1 - s + s = 1 by ring)
    have hγs : γ s = (1 - s) • q + s • p := by
      simp only [hγdef, smul_sub, sub_smul, one_smul]; abel
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hγ0, hγs, sub_zero,
      div_le_iff₀ hs0]
    simp only [smul_eq_mul] at hconv
    rw [norm_sub_rev q p] at hconv
    nlinarith
  have hlim : Tendsto (fun s : ℝ => K - (1 - s) * (μ / 2 * ‖p - q‖ ^ 2)) (𝓝[Ioc 0 1] 0)
      (𝓝 (K - (1 - 0) * (μ / 2 * ‖p - q‖ ^ 2))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((continuous_const.sub ((continuous_const.sub continuous_id).mul
      continuous_const))).tendsto 0
  have := le_of_tendsto_of_tendsto hslope hlim
    (eventually_nhdsWithin_of_forall fun s hs => hbound s hs)
  simp only [sub_zero, one_mul] at this
  linarith

/-- Two-sided first-order sandwich from `μ`-strong convexity and an `H`-Lipschitz derivative
on a convex set `S` (the paper's "`μ`-strongly convex and `H`-smooth on the convex hull"). -/
theorem firstOrder_of_strongConvex_smooth {S : Set F} {μ H : ℝ} {g : F → ℝ}
    (hg : StrongConvexOn S μ g) (J : F → F →L[ℝ] ℝ) (hJ : ∀ z ∈ S, HasFDerivWithinAt g (J z) S z)
    (hL : ∀ a ∈ S, ∀ b ∈ S, ‖J a - J b‖ ≤ H * ‖a - b‖) :
    ∀ p ∈ S, ∀ q ∈ S, μ / 2 * ‖p - q‖ ^ 2 ≤ g p - g q - J q (p - q) ∧
      g p - g q - J q (p - q) ≤ H / 2 * ‖p - q‖ ^ 2 := by
  intro p hp q hq
  refine ⟨strongConvexOn_firstOrder hg hq (hJ q hq) hp, ?_⟩
  have h := taylor_remainder_le hJ hL (hg.1.segment_subset hq hp)
  rw [Real.norm_eq_abs] at h
  exact (abs_le.mp h).2

end EMA
