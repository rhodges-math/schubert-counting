module

public import SchubertCounting.Paper.CountingLabelSpace
public import SchubertCounting.Paper.CountingWordsCoxeter

/-!
# The dimension count `N = m + ℓ(w)`

For a balanced triple, `ℓ(w) = ℓ(u) + ℓ(v)` with `a = w₀u`, `a' = w₀v`, `z = w₀w` and
`z ≤ a`, `z ≤ a'`, the `N` lower positions are as many as the `m` allowed positions of the linear
space (2.10) and the `ℓ(w)` shear parameters of (2.10) together (§2.6).
* `coxeterLength_eq_sum`: the length of `a` counts the pairs `j < i` with `a⁻¹ j > a⁻¹ i`
  (the insertion word of `a` is reduced, `length_insertionWord`).
* `card_allowedPos`: `m = n + ℓ(z)`.
* `length_rev_mul_add`: `ℓ(w₀u) + ℓ(u) = ℓ(w₀)`, the number of strictly lower positions.
* `card_allowedPos_add_numParams`: `m + ℓ(w) = N`.
-/

@[expose] public section

namespace Counting

variable {n : ℕ}

open BruhatIntervals.TypeA

/-- The number of pairs of `Fin n` satisfying a relation, as a double sum. -/
def pairCount (P : Fin n → Fin n → Prop) [∀ i j, Decidable (P i j)] : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if P i j then 1 else 0

/-- Counting with a filter. -/
theorem card_filter_eq_sum (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ j : Fin n, if p j then 1 else 0 := by
  rw [Finset.card_filter]

/-- The insertion word has `∑_j (j - insertPos a j)` letters. -/
theorem length_insertionWordUpTo_eq (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    (insertionWordUpTo a m).length =
      ∑ j : Fin n, if j.val < m then j.val - insertPos a j else 0 := by
  induction m with
  | zero => simp [insertionWordUpTo]
  | succ m ih =>
    rw [insertionWordUpTo_succ a m (by omega), List.length_append, ih (by omega),
      insertionBlock, length_descBlock]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin n))]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, Nat.lt_succ_self]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.val ≠ m := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
    by_cases h : j.val < m
    · simp [h, Nat.lt_succ_of_lt h]
    · have : ¬ j.val < m + 1 := by omega
      simp [h, this]

/-- `j - insertPos a j` counts the `y < j` with `a⁻¹ j < a⁻¹ y`. -/
theorem sub_insertPos_eq (a : Equiv.Perm (Fin n)) (j : Fin n) :
    j.val - insertPos a j = ∑ y : Fin n, if y < j ∧ a.symm j < a.symm y then 1 else 0 := by
  have h1 : (Finset.univ.filter fun y : Fin n => y.val < j.val).card = j.val := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right j.isLt.le
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun y : Fin n => y.val < j.val) (fun y => a.symm y < a.symm j)
  rw [Finset.filter_filter, Finset.filter_filter, h1] at h2
  rw [insertPos, ← card_filter_eq_sum]
  have h3 : (Finset.univ.filter fun y : Fin n => y.val < j.val ∧ ¬ a.symm y < a.symm j) =
      Finset.univ.filter fun y => y < j ∧ a.symm j < a.symm y := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.lt_def]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, lt_of_le_of_ne h' fun he => ?_⟩
      have := a.symm.injective (Fin.ext he)
      omega
    · rintro ⟨h, h'⟩; exact ⟨h, h'.le⟩
  rw [← h3]
  omega

/-- **Coxeter length counts inversions**: `ℓ(a)` is the number of pairs `j < i` with
`a⁻¹ i < a⁻¹ j`. -/
theorem coxeterLength_eq_sum (a : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).length a =
      pairCount fun i j => j < i ∧ a.symm i < a.symm j := by
  rw [← length_insertionWord, insertionWord, length_insertionWordUpTo_eq a n le_rfl, pairCount]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceIte]
  rw [sub_insertPos_eq]

/-- Cardinalities of subtypes of pairs as double sums. -/
theorem card_pairs (P : Fin n → Fin n → Prop) [∀ i j, Decidable (P i j)] :
    Fintype.card {p : Fin n × Fin n // P p.1 p.2} = pairCount P := by
  rw [Fintype.card_subtype, Finset.card_filter, pairCount, ← Finset.univ_product_univ,
    Finset.sum_product]

/-- `m = n + ℓ(z)`: the allowed positions are the diagonal and the inversions of `z⁻¹`. -/
theorem card_allowedPos (z : Equiv.Perm (Fin n)) :
    Fintype.card (AllowedPos z) = n + (permutationCoxeterSystem n).length z := by
  have h1 : Fintype.card (AllowedPos z) =
      pairCount fun i j => j ≤ i ∧ z.symm i ≤ z.symm j :=
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Fin n × Fin n => p.2 ≤ p.1) fun p => z.symm p.1 ≤ z.symm p.2)).trans
      (card_pairs fun i j => j ≤ i ∧ z.symm i ≤ z.symm j)
  rw [h1, coxeterLength_eq_sum, pairCount, pairCount]
  have h2 : ∀ i : Fin n, (∑ j : Fin n, if j ≤ i ∧ z.symm i ≤ z.symm j then 1 else 0) =
      1 + ∑ j : Fin n, if j < i ∧ z.symm i < z.symm j then 1 else 0 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [le_refl, and_self, ↓reduceIte, lt_self_iff_false, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hz : z.symm i ≠ z.symm j := fun h => hji (z.symm.injective h).symm
    simp only [le_iff_lt_or_eq, hji, or_false, hz]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib]
  simp

/-- `N = n + ℓ(w₀)`: the lower positions are the diagonal and the strictly lower ones. -/
theorem numLower_eq (n : ℕ) : numLower n = n + pairCount fun i j : Fin n => j < i := by
  have h1 : numLower n = pairCount fun i j : Fin n => j ≤ i :=
    (Fintype.card_congr (β := {p : Fin n × Fin n // p.2 ≤ p.1}) (Equiv.refl (LowerPos n))).trans
      (card_pairs fun i j => j ≤ i)
  rw [h1, pairCount, pairCount]
  have h2 : ∀ i : Fin n, (∑ j : Fin n, if j ≤ i then 1 else 0) =
      1 + ∑ j : Fin n, if j < i then 1 else 0 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [le_refl, ↓reduceIte, lt_self_iff_false, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    simp only [le_iff_lt_or_eq, hji, or_false]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib]
  simp

/-- **`ℓ(w₀u) + ℓ(u) = ℓ(w₀)`**, the number of strictly lower positions. -/
theorem length_rev_mul_add (u : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).length (Fin.revPerm * u) + (permutationCoxeterSystem n).length u =
      pairCount fun i j : Fin n => j < i := by
  rw [coxeterLength_eq_sum, coxeterLength_eq_sum, pairCount, pairCount, pairCount]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      if j < i ∧ (Fin.revPerm * u).symm i < (Fin.revPerm * u).symm j then 1 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i ∧ u.symm j < u.symm i then 1 else 0 := by
    rw [Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Fin.revPerm_apply, Fin.rev_rev,
      Fin.revPerm_symm, Fin.rev_lt_rev]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j < i
  · have hne : u.symm j ≠ u.symm i := fun h => hji.ne (u.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hji, h, not_lt.2 h.le]
    · simp [hji, h, not_lt.2 h.le]
  · simp [hji]

/-- **The dimension count** `m + ℓ(w) = N` for a balanced triple with `z ≤ a`, `z ≤ a'`. -/
theorem card_allowedPos_add_numParams (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v)) :
    Fintype.card (AllowedPos (Fin.revPerm * w)) +
      numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) = numLower n := by
  rw [numParams, paramCount_eq hz, paramCount_eq hz', card_allowedPos, numLower_eq]
  have h1 := hz.length_le
  have h2 := hz'.length_le
  have hu := length_rev_mul_add u
  have hv := length_rev_mul_add v
  have hw := length_rev_mul_add w
  omega

end Counting
