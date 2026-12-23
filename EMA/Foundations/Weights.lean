/-
EMA weights `q_{T,t}` for a general deterministic decay schedule `β : ℕ → ℝ`
(appendix A, `lem:ema_expansion`).

Paper convention: `β_{s:T} = ∏_{k=s}^{T-1} β_k` (`β_{T:T} = 1`),
`q_{T,0} = β_{0:T}`, and `q_{T,t} = (1 - β_{t-1}) β_{t:T}` for `1 ≤ t ≤ T`.
All sums over the history are `∑ t ∈ Finset.range (T + 1)`, i.e. `t = 0, …, T`.
-/
import Mathlib

namespace EMA

open Finset

noncomputable section

/-- Retention product `β_{s:T} = ∏_{k=s}^{T-1} β_k` (with `β_{T:T} = 1`). -/
def retProd (β : ℕ → ℝ) (s T : ℕ) : ℝ :=
  ∏ k ∈ Ico s T, β k

@[simp] lemma retProd_self (β : ℕ → ℝ) (T : ℕ) : retProd β T T = 1 := by
  simp [retProd]

lemma retProd_of_ge (β : ℕ → ℝ) {s T : ℕ} (h : T ≤ s) : retProd β s T = 1 := by
  simp [retProd, Ico_eq_empty_of_le h]

lemma retProd_succ_right (β : ℕ → ℝ) {s T : ℕ} (h : s ≤ T) :
    retProd β s (T + 1) = retProd β s T * β T := by
  unfold retProd
  have hIco : Ico s (T + 1) = insert T (Ico s T) := by
    ext k
    simp only [mem_Ico, mem_insert]
    omega
  have hT : T ∉ Ico s T := by simp
  rw [hIco, prod_insert hT, mul_comm]

lemma retProd_succ_left (β : ℕ → ℝ) {s T : ℕ} (h : s < T) :
    retProd β s T = β s * retProd β (s + 1) T := by
  unfold retProd
  have hIco : Ico s T = insert s (Ico (s + 1) T) := by
    ext k
    simp only [mem_Ico, mem_insert]
    omega
  have hs : s ∉ Ico (s + 1) T := by
    simp only [mem_Ico]
    omega
  rw [hIco, prod_insert hs]

lemma retProd_mul (β : ℕ → ℝ) {r s T : ℕ} (hrs : r ≤ s) (hsT : s ≤ T) :
    retProd β r s * retProd β s T = retProd β r T := by
  unfold retProd
  exact prod_Ico_consecutive β hrs hsT

@[simp] lemma retProd_step (β : ℕ → ℝ) (t : ℕ) : retProd β t (t + 1) = β t := by
  rw [retProd_succ_right β le_rfl, retProd_self, one_mul]

lemma retProd_pos {β : ℕ → ℝ} (hβ0 : ∀ k, 0 < β k) (s T : ℕ) : 0 < retProd β s T := by
  unfold retProd
  exact prod_pos fun k _ => hβ0 k

lemma retProd_nonneg {β : ℕ → ℝ} (hβ0 : ∀ k, 0 ≤ β k) (s T : ℕ) : 0 ≤ retProd β s T := by
  unfold retProd
  exact prod_nonneg fun k _ => hβ0 k

lemma retProd_ne_zero {β : ℕ → ℝ} (hβ : ∀ k, β k ≠ 0) (s T : ℕ) : retProd β s T ≠ 0 := by
  unfold retProd
  exact prod_ne_zero_iff.mpr fun k _ => hβ k

lemma retProd_le_one {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (s T : ℕ) :
    retProd β s T ≤ 1 := by
  classical
  unfold retProd
  have hprod (S : Finset ℕ) : (∏ k ∈ S, β k) ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha]
      calc
        β a * (∏ k ∈ S, β k) ≤ β a * 1 := mul_le_mul_of_nonneg_left ih (hβ0 a)
        _ ≤ 1 := by simpa using hβ1 a
  exact hprod (Ico s T)

lemma retProd_telescope (β : ℕ → ℝ) (s : ℕ) : ∀ T ≥ s,
    ∑ k ∈ Ico s T, (1 - β k) * retProd β s k = 1 - retProd β s T := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [sum_Ico_succ_top hT, ih, retProd_succ_right β hT]
    ring

/-- The EMA weight `q_{T,t}` for a general schedule `β : ℕ → ℝ`:
`q_{T,0} = β_{0:T}` and `q_{T,t} = (1 - β_{t-1}) β_{t:T}` for `1 ≤ t ≤ T`. -/
def weight (β : ℕ → ℝ) (T t : ℕ) : ℝ :=
  if t = 0 then retProd β 0 T else (1 - β (t - 1)) * retProd β t T

@[simp] lemma weight_zero_right (β : ℕ → ℝ) (T : ℕ) :
    weight β T 0 = retProd β 0 T := by
  simp [weight]

lemma weight_of_pos {β : ℕ → ℝ} {T t : ℕ} (ht : t ≠ 0) :
    weight β T t = (1 - β (t - 1)) * retProd β t T := by
  simp [weight, ht]

/-- Weight recursion `q_{T+1,t} = β_T q_{T,t}` for `t ≤ T`. -/
lemma weight_succ_of_le (β : ℕ → ℝ) {T t : ℕ} (ht : t ≤ T) :
    weight β (T + 1) t = β T * weight β T t := by
  by_cases h0 : t = 0
  · subst h0
    simp only [weight_zero_right, retProd_succ_right β (Nat.zero_le T)]
    ring
  · rw [weight_of_pos h0, weight_of_pos h0, retProd_succ_right β ht]
    ring

/-- Newest weight `q_{T+1,T+1} = 1 - β_T`. -/
@[simp] lemma weight_succ_self (β : ℕ → ℝ) (T : ℕ) :
    weight β (T + 1) (T + 1) = 1 - β T := by
  simp [weight]

/-- The weights sum to one for every real schedule `β : ℕ → ℝ`. -/
theorem weight_sum (β : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), weight β T t = 1 := by
  induction T with
  | zero => simp [weight]
  | succ T ih =>
    rw [sum_range_succ, weight_succ_self]
    have hsum : ∑ t ∈ range (T + 1), weight β (T + 1) t
        = β T * ∑ t ∈ range (T + 1), weight β T t := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      exact weight_succ_of_le β (Nat.lt_succ_iff.mp (mem_range.mp ht))
    rw [hsum, ih]; ring

/-- Positivity of the weights for `β_k ∈ (0, 1)`. -/
theorem weight_pos {β : ℕ → ℝ} (hβ0 : ∀ k, 0 < β k) (hβ1 : ∀ k, β k < 1) (T t : ℕ) :
    0 < weight β T t := by
  unfold weight
  split_ifs
  · exact retProd_pos hβ0 0 T
  · exact mul_pos (by linarith [hβ1 (t - 1)]) (retProd_pos hβ0 t T)

lemma weight_nonneg {β : ℕ → ℝ} (hβ0 : ∀ k, 0 ≤ β k) (hβ1 : ∀ k, β k ≤ 1) (T t : ℕ) :
    0 ≤ weight β T t := by
  unfold weight
  split_ifs
  · exact retProd_nonneg hβ0 0 T
  · exact mul_nonneg (by linarith [hβ1 (t - 1)]) (retProd_nonneg hβ0 t T)

/-- Mean age `τ_T = ∑_{k=1}^T β_{T-k:T}`. -/
def meanAge (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 T, retProd β (T - k) T

/-- Squared weight mass excluding time zero: `q_T^{(2)} = ∑_{t=1}^T q_{T,t}^2`. -/
def weightSqMass (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 T, (weight β T t) ^ 2

lemma weightSqMass_nonneg (β : ℕ → ℝ) (T : ℕ) : 0 ≤ weightSqMass β T :=
  sum_nonneg fun _ _ => sq_nonneg _

end

end EMA
