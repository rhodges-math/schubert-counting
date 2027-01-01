module

public import SchubertCounting.Paper.CountingWordsScan

/-!
# The forward reading and the roots of the shears

Read the word once more in product order, starting with the identity list (§2.4). At a selected
`s_i` exchange the letters in positions `i, i + 1`; at an omission keep the list. Before the
letter at position `k` the list is the prefix product `forwardPerm word z k` of the selected
subexpression. At an omission with letters `p, c` in positions `i, i + 1`, record the shear
`I + x_j E_{cp}` with root `(p, c)` (`shearRoot`). The shears are listed in product order
(`shearRoots`), one for each omission, and every root has `p < c` (`shearRoot_lt`). There are
`ℓ(a) - ℓ(z)` shears (`length_shearRoots`).
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- The forward list before the letter at position `k`: the product of the selected letters
among the first `k`. -/
noncomputable def forwardPerm (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  (scanSubexpr word z).prefixProd (permutationCoxeterSystem n) k

/-- Whether the letter at position `k` is selected by the backwards scan. -/
def isSelected (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) (k : Fin word.length) :
    Bool :=
  (scanSubexpr word z).choiceAt k

/-- The positions of the omitted letters, in product order. -/
def omittedPositions (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    List (Fin word.length) :=
  (List.finRange word.length).filter fun k => !isSelected word z k

/-- The root `(p, c)` at position `k`: the letters in positions `i, i + 1` of the forward list,
where `s_i` is the letter at `k`. The shear recorded there is `I + x E_{cp}`. -/
noncomputable def shearRoot (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
    (k : Fin word.length) : Fin n × Fin n :=
  (forwardPerm word z k (letterLeft word[k.val]), forwardPerm word z k (letterRight word[k.val]))

/-- The roots of the shears, one for each omission, in product order. -/
noncomputable def shearRoots (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    List (Fin n × Fin n) :=
  (omittedPositions word z).map (shearRoot word z)

/-- **The roots satisfy `p < c`.** At every letter, and in particular at every omission, the
forward list has its letters in positions `i, i + 1` in increasing order. -/
theorem shearRoot_lt {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (k : Fin word.length) : (shearRoot word z k).1 < (shearRoot word z k).2 := by
  have h := ((positive_distinguished_iff _ _).mp ⟨(scanSubexpr_eq hred hz).2.1,
    (scanSubexpr_eq hred hz).2.2.1⟩) k
  rw [isRightDescent_iff_letters, not_lt] at h
  refine lt_of_le_of_ne h fun heq => ?_
  have := congrArg Fin.val ((forwardPerm word z k).injective heq)
  simp [letterLeft, letterRight] at this

/-- The choices listed by position are the choices of the scan. -/
theorem map_isSelected_finRange (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    (List.finRange word.length).map (isSelected word z) = (backwardScan word z).2 := by
  apply List.ext_getElem
  · simp [length_backwardScan]
  · intro k h1 h2
    simp [isSelected, scanSubexpr, Subexpression.choiceAt]

/-- The number of omitted positions is the number of omissions of the scan. -/
theorem length_omittedPositions (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    (omittedPositions word z).length = (backwardScan word z).2.count false := by
  rw [← map_isSelected_finRange, List.count_eq_length_filter, List.filter_map,
    List.length_map, omittedPositions]
  congr 2

/-- **There are `ℓ(a) - ℓ(z)` shears**, for a reduced word of `a` and `z ≤ a`. -/
theorem length_shearRoots {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word)) :
    (shearRoots word z).length =
      (permutationCoxeterSystem n).length ((permutationCoxeterSystem n).wordProd word) -
        (permutationCoxeterSystem n).length z := by
  rw [shearRoots, List.length_map, length_omittedPositions, count_false_scan hred hz]

/-- Every recorded root `(p, c)` satisfies `p < c`. -/
theorem lt_of_mem_shearRoots {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    {r : Fin n × Fin n} (hr : r ∈ shearRoots word z) : r.1 < r.2 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
  exact shearRoot_lt hred hz k

end Counting
