/-
Finite subset-sum combinatorics behind `thm:dataset_memory` (Hoeffding–Efron–Stein
bookkeeping on the Boolean lattice of index sets).

* `sum_powerset_insert_cancel` : sign-reversing cancellation over the subsets of `insert i s`.
* `mobius_powerset` : `∑_{J ⊆ A} ∑_{B ⊆ J} (-1)^{|J \ B|} f(B) = f(A)`.
* `sum_interval_sign` : `∑_{B ⊆ J'} [J ⊆ B] (-1)^{|J' \ B|} = [J = J']`.
* `sum_symmDiff_sign` : `∑_{K, L ⊆ I} (-1)^{|K|+|L|} f(K ∆ L) = 2^{|I|} ∑_{M ⊆ I} (-1)^{|M|} f(M)`.
* `sum_sign_disjoint` : `∑_{M ⊆ I} (-1)^{|M|} ∑_{J ⊆ Mᶜ} D_J = ∑_{J ⊇ I} D_J`.
* `sum_choose_inversion` : `∑_k C(n,k) [j ≤ k] (-1)^{k-j} C(k,j) = [n = j]`.
* `alternating_partial_choose` : `∑_{k ≤ p} (-1)^k C(n,k) = (-1)^p C(n-1,p)` for `n ≥ 1`.
-/
import Mathlib

namespace EMA

open Finset

section Cancel

variable {α M : Type*} [DecidableEq α] [AddCommGroup M]

/-- Sign-reversing cancellation: if `i ∉ s` and `φ (insert i A) = -φ A` for every `A ⊆ s`, then
`∑_{A ⊆ insert i s} φ A = 0`. -/
lemma sum_powerset_insert_cancel {s : Finset α} {i : α} (hi : i ∉ s) (φ : Finset α → M)
    (hφ : ∀ A ∈ s.powerset, φ (insert i A) = -φ A) :
    ∑ A ∈ (insert i s).powerset, φ A = 0 := by
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  exact sum_eq_zero fun A hA => by rw [hφ A hA]; abel

lemma card_sdiff_insert_of_subset {J A : Finset α} {i : α} (hiJ : i ∈ J) (hiA : i ∉ A) :
    (J \ A).card = (J \ insert i A).card + 1 := by
  have h : J \ A = insert i (J \ insert i A) := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨hx, hxA⟩
      by_cases hxi : x = i
      · exact Or.inl hxi
      · exact Or.inr ⟨hx, by tauto⟩
    · rintro (rfl | ⟨hx, hxA⟩)
      · exact ⟨hiJ, hiA⟩
      · exact ⟨hx, by tauto⟩
  rw [h, card_insert_of_notMem (by simp)]

end Cancel

section Mobius

variable {α M : Type*} [DecidableEq α] [AddCommGroup M] [Module ℝ M]

/-- Möbius inversion on the Boolean lattice:
`∑_{J ⊆ A} ∑_{B ⊆ J} (-1)^{|J \ B|} f(B) = f(A)`. -/
theorem mobius_powerset (A : Finset α) (f : Finset α → M) :
    ∑ J ∈ A.powerset, ∑ B ∈ J.powerset, ((-1 : ℝ) ^ (J \ B).card) • f B = f A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha]
    have key : ∀ J ∈ A.powerset,
        ∑ B ∈ (insert a J).powerset, ((-1 : ℝ) ^ (insert a J \ B).card) • f B
          = -∑ B ∈ J.powerset, ((-1 : ℝ) ^ (J \ B).card) • f B
            + ∑ B ∈ J.powerset, ((-1 : ℝ) ^ (J \ B).card) • f (insert a B) := by
      intro J hJ
      have haJ : a ∉ J := fun h => ha (mem_powerset.mp hJ h)
      rw [sum_powerset_insert haJ]
      congr 1
      · rw [← sum_neg_distrib]
        refine sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => haJ (mem_powerset.mp hB h)
        have : insert a J \ B = insert a (J \ B) := by
          ext x; simp only [mem_sdiff, mem_insert]
          constructor
          · rintro ⟨hx | hx, hxB⟩
            · exact Or.inl hx
            · exact Or.inr ⟨hx, hxB⟩
          · rintro (rfl | ⟨hx, hxB⟩)
            · exact ⟨Or.inl rfl, haB⟩
            · exact ⟨Or.inr hx, hxB⟩
        rw [this, card_insert_of_notMem (by simp [haJ]), pow_succ, mul_neg_one, neg_smul]
      · refine sum_congr rfl fun B hB => ?_
        have : insert a J \ insert a B = J \ B := by
          ext x; simp only [mem_sdiff, mem_insert]
          constructor
          · rintro ⟨hx | hx, hxB⟩
            · exact absurd (Or.inl hx) hxB
            · exact ⟨hx, fun h => hxB (Or.inr h)⟩
          · rintro ⟨hx, hxB⟩
            refine ⟨Or.inr hx, ?_⟩
            rintro (rfl | h)
            · exact haJ hx
            · exact hxB h
        rw [this]
    rw [sum_congr rfl key, sum_add_distrib, sum_neg_distrib]
    have := ih (fun B => f (insert a B))
    rw [this]; abel

/-- `∑_{B ⊆ J'} [J ⊆ B] (-1)^{|J' \ B|} = [J = J']`. -/
theorem sum_interval_sign (J J' : Finset α) :
    ∑ B ∈ J'.powerset, (if J ⊆ B then (-1 : ℝ) ^ (J' \ B).card else 0)
      = if J = J' then 1 else 0 := by
  by_cases hJ : J ⊆ J'
  · by_cases hEq : J = J'
    · subst hEq
      rw [if_pos rfl, sum_eq_single_of_mem J (mem_powerset_self J)]
      · simp
      · intro B hB hBJ
        rw [if_neg]
        intro h
        exact hBJ (le_antisymm (mem_powerset.mp hB) h)
    · rw [if_neg hEq]
      obtain ⟨i, hiJ', hiJ⟩ : ∃ i ∈ J', i ∉ J := by
        by_contra h
        push_neg at h
        exact hEq (le_antisymm hJ h)
      have hJ'eq : J' = insert i (J'.erase i) := (insert_erase hiJ').symm
      rw [hJ'eq]
      refine sum_powerset_insert_cancel (notMem_erase i J') _ fun A hA => ?_
      have hiA : i ∉ A := fun h => notMem_erase i J' (mem_powerset.mp hA h)
      have hsub : J ⊆ insert i A ↔ J ⊆ A := by
        constructor
        · intro h x hx
          rcases mem_insert.mp (h hx) with rfl | h'
          · exact absurd hx hiJ
          · exact h'
        · intro h; exact h.trans (subset_insert _ _)
      have hcard := card_sdiff_insert_of_subset (J := insert i (J'.erase i)) (mem_insert_self i _)
        hiA
      by_cases hJA : J ⊆ A
      · rw [if_pos (hsub.mpr hJA), if_pos hJA, hcard, pow_succ]; ring
      · rw [if_neg (fun h => hJA (hsub.mp h)), if_neg hJA, neg_zero]
  · rw [if_neg (show ¬ J = J' from fun h => hJ (h ▸ subset_refl J))]
    refine sum_eq_zero fun B hB => ?_
    rw [if_neg]
    intro h
    exact hJ (h.trans (mem_powerset.mp hB))

end Mobius

section SymmDiff

variable {α : Type*} [DecidableEq α]

lemma insert_symmDiff_left {K L : Finset α} {a : α} (hK : a ∉ K) (hL : a ∉ L) :
    symmDiff (insert a K) L = insert a (symmDiff K L) := by
  ext x; simp only [mem_symmDiff, mem_insert]
  by_cases hx : x = a
  · subst hx; simp [hK, hL]
  · simp [hx]

lemma insert_symmDiff_right {K L : Finset α} {a : α} (hK : a ∉ K) (hL : a ∉ L) :
    symmDiff K (insert a L) = insert a (symmDiff K L) := by
  rw [symmDiff_comm, insert_symmDiff_left hL hK, symmDiff_comm]

lemma insert_symmDiff_insert {K L : Finset α} {a : α} (hK : a ∉ K) (hL : a ∉ L) :
    symmDiff (insert a K) (insert a L) = symmDiff K L := by
  ext x; simp only [mem_symmDiff, mem_insert]
  by_cases hx : x = a
  · subst hx; simp [hK, hL]
  · simp [hx]

/-- `∑_{K, L ⊆ I} (-1)^{|K|+|L|} f(K ∆ L) = 2^{|I|} ∑_{M ⊆ I} (-1)^{|M|} f(M)`. -/
theorem sum_symmDiff_sign (I : Finset α) (f : Finset α → ℝ) :
    ∑ K ∈ I.powerset, ∑ L ∈ I.powerset, (-1 : ℝ) ^ (K.card + L.card) * f (symmDiff K L)
      = 2 ^ I.card * ∑ M ∈ I.powerset, (-1 : ℝ) ^ M.card * f M := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a I ha ih =>
    have hnot : ∀ K ∈ I.powerset, a ∉ K := fun K hK h => ha (mem_powerset.mp hK h)
    have step : ∑ K ∈ (insert a I).powerset, ∑ L ∈ (insert a I).powerset,
        (-1 : ℝ) ^ (K.card + L.card) * f (symmDiff K L)
        = 2 * ∑ K ∈ I.powerset, ∑ L ∈ I.powerset, (-1 : ℝ) ^ (K.card + L.card)
            * (f (symmDiff K L) - f (insert a (symmDiff K L))) := by
      rw [sum_powerset_insert ha, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun K hK => ?_
      rw [sum_powerset_insert ha, sum_powerset_insert ha, mul_sum]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun L hL => ?_
      have hK' := hnot K hK
      have hL' := hnot L hL
      rw [card_insert_of_notMem hK', card_insert_of_notMem hL', insert_symmDiff_left hK' hL',
        insert_symmDiff_right hK' hL', insert_symmDiff_insert hK' hL']
      have e1 : (-1 : ℝ) ^ (K.card + (L.card + 1)) = -(-1) ^ (K.card + L.card) := by
        rw [← add_assoc, pow_succ]; ring
      have e2 : (-1 : ℝ) ^ (K.card + 1 + L.card) = -(-1) ^ (K.card + L.card) := by
        rw [add_right_comm, pow_succ]; ring
      have e3 : (-1 : ℝ) ^ (K.card + 1 + (L.card + 1)) = (-1) ^ (K.card + L.card) := by
        rw [show K.card + 1 + (L.card + 1) = K.card + L.card + 2 by ring, pow_add]; norm_num
      rw [e1, e2, e3]; ring
    rw [step, ih (fun M => f M - f (insert a M)), card_insert_of_notMem ha,
      sum_powerset_insert ha, pow_succ]
    have : ∑ M ∈ I.powerset, (-1 : ℝ) ^ (insert a M).card * f (insert a M)
        = -∑ M ∈ I.powerset, (-1 : ℝ) ^ M.card * f (insert a M) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun M hM => ?_
      rw [card_insert_of_notMem (hnot M hM), pow_succ]; ring
    rw [this]
    simp only [mul_sub, sum_sub_distrib]
    ring

end SymmDiff

section Disjoint

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `∑_{M ⊆ I} (-1)^{|M|} ∑_{J ⊆ Mᶜ} D_J = ∑_{J ⊇ I} D_J`. -/
theorem sum_sign_disjoint (I : Finset α) (D : Finset α → ℝ) :
    ∑ M ∈ I.powerset, (-1 : ℝ) ^ M.card * ∑ J ∈ Mᶜ.powerset, D J
      = ∑ J ∈ univ.filter (fun J => I ⊆ J), D J := by
  have h1 : ∀ M : Finset α, ∑ J ∈ Mᶜ.powerset, D J
      = ∑ J : Finset α, if Disjoint J M then D J else 0 := by
    intro M
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext J; simp [subset_compl_iff_disjoint_right]
  simp_rw [h1, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  have h2 : ∑ M ∈ I.powerset, (-1 : ℝ) ^ M.card * (if Disjoint J M then D J else 0)
      = D J * ∑ M ∈ (I \ J).powerset, (-1 : ℝ) ^ M.card := by
    rw [mul_sum]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun M _ => by ring
    ext M
    simp only [mem_filter, mem_powerset, subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  rw [h2]
  have h3 : ∑ M ∈ (I \ J).powerset, (-1 : ℝ) ^ M.card = if I \ J = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := I \ J))
  rw [h3]
  by_cases hIJ : I ⊆ J
  · rw [if_pos (sdiff_eq_empty_iff_subset.mpr hIJ), if_pos hIJ, mul_one]
  · rw [if_neg (fun h => hIJ (sdiff_eq_empty_iff_subset.mp h)), if_neg hIJ, mul_zero]

end Disjoint

section Binomial

/-- `∑_{k=0}^n C(n,k) [j ≤ k] (-1)^{k-j} C(k,j) = [n = j]`. -/
theorem sum_choose_inversion (n j : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (if j ≤ k then (-1 : ℝ) ^ (k - j) * k.choose j else 0)
      = if n = j then 1 else 0 := by
  rcases lt_or_ge n j with hnj | hjn
  · rw [if_neg (by omega)]
    refine sum_eq_zero fun k hk => ?_
    have : k < j := by have := mem_range.mp hk; omega
    rw [if_neg (by omega), mul_zero]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
    rw [show j + d + 1 = j + (d + 1) by ring, sum_range_add]
    rw [sum_eq_zero (s := range j) fun k hk => by
      rw [if_neg (by have := mem_range.mp hk; omega), mul_zero], zero_add]
    have e : ∀ m ∈ range (d + 1), ((j + d).choose (j + m) : ℝ)
        * (if j ≤ j + m then (-1 : ℝ) ^ (j + m - j) * ((j + m).choose j : ℝ) else 0)
        = ((j + d).choose j : ℝ) * ((-1 : ℝ) ^ m * (d.choose m : ℝ)) := by
      intro m _
      rw [if_pos (by omega), show j + m - j = m by omega]
      have hc := Nat.choose_mul (n := j + d) (k := j + m) (s := j) (by omega)
      rw [show j + d - j = d by omega, show j + m - j = m by omega] at hc
      have hc' : ((j + d).choose (j + m) : ℝ) * ((j + m).choose j : ℝ)
          = ((j + d).choose j : ℝ) * (d.choose m : ℝ) := by exact_mod_cast hc
      calc ((j + d).choose (j + m) : ℝ) * ((-1 : ℝ) ^ m * ((j + m).choose j : ℝ))
          = (-1 : ℝ) ^ m * (((j + d).choose (j + m) : ℝ) * ((j + m).choose j : ℝ)) := by ring
        _ = _ := by rw [hc']; ring
    rw [sum_congr rfl e, ← mul_sum]
    have h := Int.alternating_sum_range_choose (n := d)
    have h' : ∑ m ∈ range (d + 1), (-1 : ℝ) ^ m * (d.choose m : ℝ) = if d = 0 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h
      push_cast at this
      rw [this]
    rw [h']
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg hd, if_neg (by omega), mul_zero]

/-- Partial alternating binomial sums: `∑_{k=0}^p (-1)^k C(n,k) = (-1)^p C(n-1,p)` for `n ≥ 1`. -/
theorem alternating_partial_choose {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) = (-1) ^ p * ((n - 1).choose p : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m - 1 = m by omega]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, ih, show 1 + m = m + 1 by ring, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]; ring

/-- Coefficient sum for the Bonferroni truncation: for `n ≥ 1`,
`∑_{k=0}^n C(n,k) [1 ≤ k ≤ p] (-1)^{k+1} = 1 - (-1)^p C(n-1,p)`. -/
theorem sum_choose_truncated {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (if 1 ≤ k ∧ k ≤ p then (-1 : ℝ) ^ (k + 1) else 0)
      = 1 - (-1) ^ p * ((n - 1).choose p : ℝ) := by
  set h : ℕ → ℝ := fun k => (n.choose k : ℝ) *
    (if 1 ≤ k ∧ k ≤ p then (-1 : ℝ) ^ (k + 1) else 0) with hh
  -- both `range (n + 1)` and `range (p + 1)` can be extended to `range (n + p + 1)`
  have hext : ∀ q, q ≤ n + p → (∀ k, q < k → h k = 0) →
      ∑ k ∈ range (q + 1), h k = ∑ k ∈ range (n + p + 1), h k := by
    intro q hq hg
    refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk' => ?_
    exact hg k (by simp at hk'; omega)
  have hL := hext n (by omega) fun k hk => by
    simp only [hh]; rw [Nat.choose_eq_zero_of_lt hk]; simp
  have hR := hext p (by omega) fun k hk => by
    simp only [hh]; rw [if_neg (by omega), mul_zero]
  rw [hL, ← hR, ← alternating_partial_choose hn p, sum_range_succ', sum_range_succ']
  have e : ∀ k ∈ range p, h (k + 1) = -((-1 : ℝ) ^ (k + 1) * (n.choose (k + 1) : ℝ)) := by
    intro k hk
    have := mem_range.mp hk
    simp only [hh]
    rw [if_pos ⟨by omega, by omega⟩, pow_succ (-1 : ℝ) (k + 1)]; ring
  rw [sum_congr rfl e, sum_neg_distrib]
  simp [hh]

end Binomial

end EMA
