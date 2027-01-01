module

public import SchubertCounting.Paper.CountingWords

/-!
# The product of the insertion word

The insertion word of `a` (§2.4) has product `a` (`wordPerm_insertionWord`). After inserting the
letters below `m`, the list is the restriction of `a` to `{0, …, m - 1}` followed by
`m, …, n - 1`: a letter `v < m` sits in position `restrictPos a m v`, the number of letters below
`m` to its left in `a` (`wordPerm_insertionWordUpTo`).
-/

@[expose] public section

namespace Counting

variable {n : ℕ}

/-- The number of letters `y < m` to the left of `v` in `a`. -/
def leftCount (a : Equiv.Perm (Fin n)) (m : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n => y.val < m ∧ a.symm y < a.symm v).card

/-- The position of the letter `v` after inserting the letters below `m`. -/
def restrictPos (a : Equiv.Perm (Fin n)) (m : ℕ) (v : Fin n) : ℕ :=
  if v.val < m then leftCount a m v else v.val

/-- The insertion position of `j` counts the letters below `j` to its left. -/
theorem insertPos_eq_leftCount (a : Equiv.Perm (Fin n)) (j : Fin n) :
    insertPos a j = leftCount a j.val j := rfl

/-- Raising the bound from `m` to `m + 1` adds the letter `m` when it lies to the left of `v`. -/
theorem leftCount_succ (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) (v : Fin n) :
    leftCount a (m + 1) v =
      leftCount a m v + if a.symm ⟨m, hm⟩ < a.symm v then 1 else 0 := by
  unfold leftCount
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (a := (⟨m, hm⟩ : Fin n)) (by simp)]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hy, hlt⟩
      by_cases hym : y.val = m
      · exact Or.inl hym
      · exact Or.inr ⟨by omega, hlt⟩
    · rintro (hym | ⟨hy, hlt⟩)
      · have : y = ⟨m, hm⟩ := Fin.ext hym
        subst this
        exact ⟨by simp, h⟩
      · exact ⟨by omega, hlt⟩
  · refine (congrArg Finset.card ?_).trans (add_zero _).symm
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, hlt⟩
      refine ⟨?_, hlt⟩
      by_contra hym
      have : y = ⟨m, hm⟩ := Fin.ext (show y.val = m by omega)
      subst this
      exact h hlt
    · rintro ⟨hy, hlt⟩
      exact ⟨by omega, hlt⟩

/-- At most `m` letters below `m + 1` other than `v` lie to the left of `v`. -/
theorem leftCount_le (a : Equiv.Perm (Fin n)) (m : ℕ) (v : Fin n) (hv : v.val < m + 1) :
    leftCount a (m + 1) v ≤ m := by
  have hsub : (Finset.univ.filter fun y : Fin n => y.val < m + 1 ∧ a.symm y < a.symm v) ⊆
      (Finset.univ.filter fun y : Fin n => y.val < m + 1).erase v := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    exact ⟨fun h => by subst h; exact lt_irrefl _ hy.2, hy.1⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_erase_of_mem (by simpa using hv), Fin.card_filter_val_lt]
  omega

/-- With every letter inserted, the number of letters to the left of `v` is its position. -/
theorem leftCount_self (a : Equiv.Perm (Fin n)) (v : Fin n) :
    leftCount a n v = (a.symm v).val := by
  unfold leftCount
  have h : (Finset.univ.filter fun y : Fin n => y.val < n ∧ a.symm y < a.symm v) =
      (Finset.univ.filter fun p : Fin n => p.val < (a.symm v).val).map a.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨-, hlt⟩
      exact ⟨a.symm y, hlt, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(a p).isLt, by simpa using hp⟩
  rw [h, Finset.card_map, Fin.card_filter_val_lt]
  exact min_eq_right (a.symm v).isLt.le

/-- After inserting the letters below `m`, the letter `v` sits in position `restrictPos a m v`. -/
theorem wordPerm_insertionWordUpTo (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n)
    (v x : Fin n) (hx : x.val = restrictPos a m v) :
    wordPerm (insertionWordUpTo a m) x = v := by
  induction m generalizing x with
  | zero =>
    simp only [restrictPos, Nat.not_lt_zero, ↓reduceIte] at hx
    simp [insertionWordUpTo, wordPerm, Fin.ext hx]
  | succ m ih =>
    have hmn : m < n := by omega
    rw [insertionWordUpTo_succ a m hmn, wordPerm_append, Equiv.Perm.mul_apply]
    apply ih (by omega)
    have hblock := descBlock_prod_apply (⟨m, hmn⟩ : Fin n) (m - insertPos a ⟨m, hmn⟩)
      (Nat.sub_le _ _) x
    rw [insertionBlock, hblock]
    have hi : insertPos a ⟨m, hmn⟩ ≤ m := insertPos_le a ⟨m, hmn⟩
    simp only [Nat.sub_sub_self hi]
    simp only [restrictPos] at hx ⊢
    rw [insertPos_eq_leftCount] at *
    simp only at *
    by_cases hvm : v.val < m
    · have hv1 : v.val < m + 1 := by omega
      simp only [hv1, hvm, ↓reduceIte] at hx ⊢
      rw [leftCount_succ a m hmn v] at hx
      have hle := leftCount_le a m v hv1
      rw [leftCount_succ a m hmn v] at hle
      split_ifs at hx hle with hlt
      · have hsub : leftCount a m ⟨m, hmn⟩ ≤ leftCount a m v := by
          unfold leftCount
          exact Finset.card_le_card (Finset.monotone_filter_right _
            fun y _ h => ⟨h.1, h.2.trans hlt⟩)
        split_ifs <;> omega
      · have hlt' : a.symm v < a.symm ⟨m, hmn⟩ := by
          rcases lt_or_gt_of_ne (fun h => by
            have := a.symm.injective h
            rw [Fin.ext_iff] at this
            simp at this
            omega : a.symm v ≠ a.symm ⟨m, hmn⟩) with h | h
          · exact h
          · exact absurd h hlt
        have hsub : leftCount a m v < leftCount a m ⟨m, hmn⟩ := by
          unfold leftCount
          refine Finset.card_lt_card ⟨Finset.monotone_filter_right _
            fun y _ h => ⟨h.1, h.2.trans hlt'⟩, fun hs => ?_⟩
          have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvm, hlt'⟩)
          simp at this
        split_ifs <;> omega
    · by_cases hvm' : v.val = m
      · have hv1 : v.val < m + 1 := by omega
        have hv : v = ⟨m, hmn⟩ := Fin.ext hvm'
        subst hv
        simp only [hv1, hvm, ↓reduceIte] at hx ⊢
        rw [leftCount_succ a m hmn] at hx
        simp only [lt_irrefl, ↓reduceIte, Nat.add_zero] at hx
        simp [hx]
      · have hv1 : ¬ v.val < m + 1 := by omega
        simp only [hv1, hvm, ↓reduceIte] at hx ⊢
        split_ifs <;> omega

/-- **The insertion word has product `a`.** -/
theorem wordPerm_insertionWord (a : Equiv.Perm (Fin n)) : wordPerm (insertionWord a) = a := by
  ext p
  have h := wordPerm_insertionWordUpTo a n le_rfl (a p) p (by
    simp [restrictPos, leftCount_self])
  rw [insertionWord, h]

end Counting
