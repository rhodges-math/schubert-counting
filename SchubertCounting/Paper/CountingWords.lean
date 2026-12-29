import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Letters, adjacent transpositions and the insertion word

Permutations of `{0, …, n - 1}` are written in one-line notation and multiplied by composition,
so that right multiplication by the adjacent transposition `s_i` exchanges the letters in
positions `i` and `i + 1`. A letter of a word is an index `i : Fin (n - 1)`.

The insertion reduced word of `a` (§2.4) inserts `1, …, n - 1` in turn, beginning with `0`. The
letter `j` has position `insertPos a j` in the restriction of `a` to `{0, …, j}`, the number of
smaller letters before it, and its insertion appends `s_{j-1} ⋯ s_i` with `i = insertPos a j`
(`insertionBlock`). This file also computes the product of such a descending block
(`descBlock_prod_apply`): it carries position `i` to `j` and shifts `i + 1, …, j` down by one.
-/

namespace Counting

variable {n : ℕ}

/-- The left position `i` of the letter `i`. -/
def letterLeft (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The right position `i + 1` of the letter `i`. -/
def letterRight (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- The adjacent transposition `s_i`, exchanging `i` and `i + 1`. -/
def adjSwap (i : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (letterLeft i) (letterRight i)

/-- The product `s_{i_1} ⋯ s_{i_k}` of a word. -/
def wordPerm (word : List (Fin (n - 1))) : Equiv.Perm (Fin n) := (word.map adjSwap).prod

/-- The product of a concatenation is the product of the products. -/
theorem wordPerm_append (u v : List (Fin (n - 1))) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm]

/-- The product of a one-letter word. -/
theorem wordPerm_singleton (i : Fin (n - 1)) : wordPerm [i] = adjSwap i := by
  simp [wordPerm]

/-- The descending block `s_{j-1} s_{j-2} ⋯ s_{j-c}` of `c ≤ j` letters. -/
def descBlock (j : Fin n) (c : ℕ) (hc : c ≤ j.val) : List (Fin (n - 1)) :=
  List.ofFn fun t : Fin c => ⟨j.val - 1 - t.val, by omega⟩

/-- A descending block has `c` letters. -/
theorem length_descBlock (j : Fin n) (c : ℕ) (hc : c ≤ j.val) :
    (descBlock j c hc).length = c := by
  simp [descBlock]

/-- The product of a descending block `s_{j-1} ⋯ s_i`, with `i = j - c`, carries `i` to `j`,
shifts `i + 1, …, j` down by one and fixes everything else. -/
theorem descBlock_prod_apply (j : Fin n) (c : ℕ) (hc : c ≤ j.val) (x : Fin n) :
    (wordPerm (descBlock j c hc) x).val =
      if x.val = j.val - c then j.val
      else if j.val - c < x.val ∧ x.val ≤ j.val then x.val - 1 else x.val := by
  induction c generalizing x with
  | zero =>
    simp only [descBlock, List.ofFn_zero, wordPerm, List.map_nil, List.prod_nil,
      Equiv.Perm.coe_one, id_eq, Nat.sub_zero]
    split_ifs <;> omega
  | succ c ih =>
    have hblock : descBlock j (c + 1) hc =
        descBlock j c (by omega) ++ [⟨j.val - 1 - c, by omega⟩] := by
      simp only [descBlock, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
        Fin.val_last]
    rw [hblock, wordPerm_append, wordPerm_singleton, Equiv.Perm.mul_apply, ih]
    simp only [adjSwap, letterLeft, letterRight, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

/-- The position of the letter `j` in the restriction of `a` to `{0, …, j}`: the number of
smaller letters to its left. -/
def insertPos (a : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n => y.val < j.val ∧ a.symm y < a.symm j).card

/-- The insertion position of `j` is at most `j`. -/
theorem insertPos_le (a : Equiv.Perm (Fin n)) (j : Fin n) : insertPos a j ≤ j.val := by
  calc insertPos a j ≤ (Finset.univ.filter fun y : Fin n => y.val < j.val).card :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)
    _ = min n j.val := Fin.card_filter_val_lt
    _ ≤ j.val := min_le_right _ _

/-- The block `s_{j-1} ⋯ s_i` appended at the insertion of `j`, with `i = insertPos a j`. -/
def insertionBlock (a : Equiv.Perm (Fin n)) (j : Fin n) : List (Fin (n - 1)) :=
  descBlock j (j.val - insertPos a j) (Nat.sub_le _ _)

/-- The insertion word after inserting the letters below `m`. -/
def insertionWordUpTo (a : Equiv.Perm (Fin n)) (m : ℕ) : List (Fin (n - 1)) :=
  (List.range m).flatMap fun j => if h : j < n then insertionBlock a ⟨j, h⟩ else []

/-- **The insertion reduced word** of `a` (§2.4): insert `1, …, n - 1` in turn, appending
`s_{j-1} ⋯ s_i` when `j` is inserted in position `i`. -/
def insertionWord (a : Equiv.Perm (Fin n)) : List (Fin (n - 1)) := insertionWordUpTo a n

/-- Inserting one more letter appends its block. -/
theorem insertionWordUpTo_succ (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) :
    insertionWordUpTo a (m + 1) = insertionWordUpTo a m ++ insertionBlock a ⟨m, hm⟩ := by
  simp [insertionWordUpTo, List.range_succ, hm]

end Counting
