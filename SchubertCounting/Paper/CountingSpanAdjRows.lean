module

public import SchubertCounting.Paper.CountingSpanRowPivots

/-! # Adjacent row exchanges and preceding spaces

For consecutive positions the two preceding spaces differ by one row. Exchanging the rows
changes exactly that intermediate space and exchanges the two rows in the calculation.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- Left multiplication by a permutation matrix reindexes the rows by its inverse. -/
theorem row_permBlock_mul (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (permBlock σ * A).row i = A.row (σ.symm i) := by
  funext j
  exact permBlock_mul_apply σ A i j

/-- The preceding space of the upper row also contains the lower row. -/
theorem laterRowSpan_letterLeft (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    laterRowSpan A (letterLeft i) =
      laterRowSpan A (letterRight i) ⊔ Submodule.span K {A.row (letterRight i)} := by
  have he : {j : Fin n | letterLeft i < j} =
      {j : Fin n | letterRight i < j} ∪ {letterRight i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      Fin.lt_def, Fin.ext_iff, letterLeft, letterRight]
    omega
  rw [laterRowSpan, he, Set.image_union, Set.image_singleton, Submodule.span_union, laterRowSpan]

/-- Apart from the cut between the exchanged rows, the lower index set is preserved. -/
theorem adjSwap_lt_iff_of_ne_left (i : Fin (n - 1)) {j k : Fin n} (hj : j ≠ letterLeft i) :
    j < adjSwap i k ↔ j < k := by
  have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
  by_cases hL : k = letterLeft i
  · subst k
    rw [show adjSwap i (letterLeft i) = letterRight i from Equiv.swap_apply_left _ _]
    change j.val < i.val + 1 ↔ j.val < i.val
    omega
  by_cases hR : k = letterRight i
  · subst k
    rw [show adjSwap i (letterRight i) = letterLeft i from Equiv.swap_apply_right _ _]
    change j.val < i.val ↔ j.val < i.val + 1
    omega
  rw [show adjSwap i k = k from Equiv.swap_apply_of_ne_of_ne hL hR]

/-- An adjacent row swap leaves all the preceding spaces except the intermediate one intact. -/
theorem laterRowSpan_adjSwap (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1))
    {j : Fin n} (hj : j ≠ letterLeft i) :
    laterRowSpan (permBlock (adjSwap i) * A) j = laterRowSpan A j := by
  have hinv : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
  have hsq (k : Fin n) : adjSwap i (adjSwap i k) = k := Equiv.swap_apply_self _ _ _
  unfold laterRowSpan
  congr 1
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨adjSwap i k, (adjSwap_lt_iff_of_ne_left i hj).mpr hk, ?_⟩
    rw [row_permBlock_mul, hinv]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨adjSwap i k, (adjSwap_lt_iff_of_ne_left i hj).mpr hk, ?_⟩
    rw [row_permBlock_mul, hinv, hsq]

/-- The upper row after an adjacent swap is exactly the previous lower row. -/
theorem row_adjSwap_upper (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    (permBlock (adjSwap i) * A).row (letterLeft i) = A.row (letterRight i) := by
  rw [row_permBlock_mul]
  simp [adjSwap]

/-- The lower row after an adjacent swap is exactly the previous upper row. -/
theorem row_adjSwap_lower (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    (permBlock (adjSwap i) * A).row (letterRight i) = A.row (letterLeft i) := by
  rw [row_permBlock_mul]
  simp [adjSwap]

/-- All rows outside an adjacent pair are fixed by exchanging it. -/
theorem row_adjSwap_of_ne (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1))
    {j : Fin n} (hL : j ≠ letterLeft i) (hR : j ≠ letterRight i) :
    (permBlock (adjSwap i) * A).row j = A.row j := by
  rw [row_permBlock_mul]
  simp [adjSwap, Equiv.swap_apply_of_ne_of_ne hL hR]

end Counting
