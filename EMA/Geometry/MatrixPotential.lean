/-
Historical covariance in Proposition B.2 in matrix form on `ℝ^d = EuclideanSpace ℝ (Fin d)`
for a general deterministic schedule `β : ℕ → ℝ`.
-/
import EMA.Geometry.MatrixForm
import EMA.Auxiliary.WeightedMomentsMatrix

namespace EMA

open Finset
open scoped Matrix

noncomputable section

variable {d : ℕ}

/-- `Q_T(z; H) = ∑_{t=0}^T q_{T,t} · ½ (z - w_t)ᵀ H (z - w_t)` for a matrix `H`. -/
def histPotMat (β : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t ∈ range (T + 1), weight β T t * ((1 / 2) * (⇑(z - w t) ⬝ᵥ (H *ᵥ ⇑(z - w t))))

lemma trace_mul_vecMulVec_self (H : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (H * Matrix.vecMulVec x x).trace = x ⬝ᵥ (H *ᵥ x) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

lemma quad_sub_comm (H : Matrix (Fin d) (Fin d) ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    ⇑(z - x) ⬝ᵥ (H *ᵥ ⇑(z - x)) = ⇑(x - z) ⬝ᵥ (H *ᵥ ⇑(x - z)) := by
  have : (⇑(z - x) : Fin d → ℝ) = -⇑(x - z) := by ext i; simp
  rw [this, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **`eq:quadratic_identity`, matrix form**:
`Q_T(z; H) = ½ tr(H Σ_T) + ½ (z - w̃_T)ᵀ H (z - w̃_T)`. -/
theorem quadratic_identity_matrix (β : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    histPotMat β H w T z
      = (1 / 2) * (H * histCovMat β w T).trace
        + (1 / 2) * (⇑(z - ema β w T) ⬝ᵥ (H *ᵥ ⇑(z - ema β w T))) := by
  have hpa := (weighted_covariance_matrix (range (T + 1)) (weight β T) w (weight_sum β T) z).1
  rw [← ema_eq_weighted β w T] at hpa
  have key : ∑ t ∈ range (T + 1), weight β T t • Matrix.vecMulVec (⇑(w t - z)) (⇑(w t - z))
      = histCovMat β w T + Matrix.vecMulVec (⇑(ema β w T - z)) (⇑(ema β w T - z)) := by
    rw [histCovMat, ← hpa]; abel
  have htr : (H * ∑ t ∈ range (T + 1),
        weight β T t • Matrix.vecMulVec (⇑(w t - z)) (⇑(w t - z))).trace
      = ∑ t ∈ range (T + 1), weight β T t * (⇑(w t - z) ⬝ᵥ (H *ᵥ ⇑(w t - z))) := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec_self, smul_eq_mul]
  rw [key, Matrix.mul_add, Matrix.trace_add, trace_mul_vecMulVec_self] at htr
  have hQ : histPotMat β H w T z
      = (1 / 2) * ∑ t ∈ range (T + 1), weight β T t * (⇑(w t - z) ⬝ᵥ (H *ᵥ ⇑(w t - z))) := by
    rw [histPotMat, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [quad_sub_comm H (w t) z]; ring
  rw [hQ, ← htr, quad_sub_comm H (ema β w T) z]
  ring

lemma isHermitian_of_isSymm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) : H.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hH

/-- **Proposition B.2, historical covariance in matrix form** on `ℝ^d`
for a general deterministic schedule `β_t ∈ (0, 1)`. -/
theorem historical_covariance_matrix {β : ℕ → ℝ} (hβ0 : ∀ k, 0 < β k) (_hβ1 : ∀ k, β k < 1)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCovMat β w T = ∑ t ∈ range T,
      lagWeight β T t • Matrix.vecMulVec (⇑(lag β w (t + 1))) (⇑(lag β w (t + 1))) ∧
    (∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → ∀ z,
      histPotMat β H w T z
        = (1 / 2) * (H * histCovMat β w T).trace
          + (1 / 2) * (⇑(z - ema β w T) ⬝ᵥ (H *ᵥ ⇑(z - ema β w T)))) ∧
    (∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → H.PosSemidef →
      {z | ∀ y, histPotMat β H w T z ≤ histPotMat β H w T y}
          = {z | ∃ k : EuclideanSpace ℝ (Fin d), H *ᵥ ⇑k = 0 ∧ z = ema β w T + k} ∧
        IsLeast (Set.range (histPotMat β H w T)) ((1 / 2) * (H * histCovMat β w T).trace)) ∧
    (∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → ¬ H.PosSemidef →
      ¬ BddBelow (Set.range (histPotMat β H w T))) := by
  refine ⟨geometry_tracking_matrix (fun k => (hβ0 k).ne') w T,
    fun H _ z => quadratic_identity_matrix β H w T z,
    fun H _ hpsd => ?_, fun H hH hnot => ?_⟩
  · have hpos : ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (H *ᵥ x) := fun x => by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
      simpa using this
    set c := (1 / 2) * (H * histCovMat β w T).trace with hc
    have hQ := quadratic_identity_matrix β H w T
    have hmin : histPotMat β H w T (ema β w T) = c := by
      rw [hQ, sub_self]; simp [hc]
    have hle : ∀ y, c ≤ histPotMat β H w T y := fun y => by
      rw [hQ]; linarith [hpos (⇑(y - ema β w T))]
    refine ⟨?_, ⟨⟨_, hmin⟩, by rintro _ ⟨y, rfl⟩; exact hle y⟩⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have h1 := hz (ema β w T)
      rw [hmin, hQ] at h1
      have h0 : ⇑(z - ema β w T) ⬝ᵥ (H *ᵥ ⇑(z - ema β w T)) = 0 :=
        le_antisymm (by linarith) (hpos _)
      have hk := (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd
        (x := ⇑(z - ema β w T))).mp (by rw [star_trivial]; exact h0)
      exact ⟨z - ema β w T, hk, by abel⟩
    · rintro ⟨k, hk, rfl⟩ y
      rw [hQ, add_sub_cancel_left, hk, dotProduct_zero, mul_zero, add_zero]
      exact hle y
  · obtain ⟨x, hx⟩ : ∃ x : Fin d → ℝ, x ⬝ᵥ (H *ᵥ x) < 0 := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      exact hnot (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨isHermitian_of_isSymm hH, fun y => by simpa using hcon y⟩)
    rintro ⟨b, hb⟩
    set c := (1 / 2) * (H * histCovMat β w T).trace
    set a := -(1 / 2) * (x ⬝ᵥ (H *ᵥ x)) with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    set r : ℝ := (|c - b| + 1) / a + 1 with hr
    have hr1 : 1 ≤ r := by
      have : 0 ≤ (|c - b| + 1) / a := div_nonneg (by positivity) ha0.le
      linarith
    have hval : histPotMat β H w T (ema β w T + r • WithLp.toLp 2 x) = c - a * r ^ 2 := by
      rw [quadratic_identity_matrix, add_sub_cancel_left]
      have : (⇑(r • WithLp.toLp 2 x) : Fin d → ℝ) = r • x := by ext i; simp
      rw [this, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ha]
      ring
    have hbz := hb ⟨_, hval⟩
    have h1 : a * r ≤ a * r ^ 2 := by
      have : r ≤ r ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this ha0.le
    have h2 : a * r = |c - b| + 1 + a := by
      rw [hr, mul_add, mul_div_cancel₀ _ ha0.ne', mul_one]
    have h3 : c - b ≤ |c - b| := le_abs_self _
    linarith

end

end EMA
