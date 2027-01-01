module

public import SchubertCounting.Paper.CountingChartsLiftStep

/-!
# The insertions one at a time (recovery of the chart parameters)

The insertion word of `a` is the word of the letters inserted before `m`, followed by the rest
(`insertionWord_eq_append`). The backwards scan from `z` reads the rest first and reaches the state
`levelState a z m`; from there it reads the first part and ends at the identity
(`levelState_scan_eq_one`). The choices on the first part are `levelChoices a z m`, and
`levelProduct a z m q` is the product of the factors of Construction 2.22 along them: the product
for the shorter word of the recovery of the chart parameters. At `m = n` it is the chart
`chartMatrix a z q`.
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The insertion word before `k` is a prefix of the one before `k + j`. -/
theorem insertionWordUpTo_prefix (a : Equiv.Perm (Fin n)) (k j : ℕ) (h : k + j ≤ n) :
    insertionWordUpTo a k <+: insertionWordUpTo a (k + j) := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    rw [← Nat.add_assoc, insertionWordUpTo_succ a (k + j) (by omega)]
    exact (ih (by omega)).trans (List.prefix_append _ _)

/-- The letters inserted from `m` on. -/
def restWord (a : Equiv.Perm (Fin n)) (m : ℕ) : List (Fin (n - 1)) :=
  (insertionWord a).drop (insertionWordUpTo a m).length

/-- The insertion word is the word before `m` followed by the rest. -/
theorem insertionWord_eq_append (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    insertionWord a = insertionWordUpTo a m ++ restWord a m := by
  have hp := insertionWordUpTo_prefix a m (n - m) (by omega)
  rw [Nat.add_sub_cancel' hm] at hp
  have ht := List.prefix_iff_eq_take.mp hp
  rw [restWord, insertionWord]
  calc insertionWordUpTo a n = (insertionWordUpTo a n).take (insertionWordUpTo a m).length ++
        (insertionWordUpTo a n).drop (insertionWordUpTo a m).length :=
        (List.take_append_drop _ _).symm
    _ = _ := by rw [← ht]

/-- The rest from `m` is the block of `m` followed by the rest from `m + 1`. -/
theorem restWord_eq (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) :
    restWord a m = insertionBlock a ⟨m, hm⟩ ++ restWord a (m + 1) := by
  have h1 := insertionWord_eq_append a m hm.le
  have h2 := insertionWord_eq_append a (m + 1) hm
  rw [insertionWordUpTo_succ a m hm, List.append_assoc, h1] at h2
  exact List.append_cancel_left h2

/-- After all insertions nothing is left. -/
theorem restWord_self (a : Equiv.Perm (Fin n)) : restWord a n = [] := by
  simp [restWord, insertionWord]

/-- The scan state after reading the letters inserted from `m` on. -/
def levelState (a z : Equiv.Perm (Fin n)) (m : ℕ) : Equiv.Perm (Fin n) :=
  (backwardScan (restWord a m) z).1

/-- The choices of the scan on the letters inserted before `m`. -/
def levelChoices (a z : Equiv.Perm (Fin n)) (m : ℕ) : List Bool :=
  (backwardScan (insertionWordUpTo a m) (levelState a z m)).2

/-- **The shorter product**: the factors of Construction 2.22 for the letters inserted before `m`.
-/
def levelProduct (a z : Equiv.Perm (Fin n)) (m : ℕ) (q : ℕ → Q) : Matrix (Fin n) (Fin n) Q :=
  factorProd (insertionWordUpTo a m) (levelChoices a z m) q

/-- The state before the block of `m` is read off the state after it. -/
theorem levelState_eq (a z : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) :
    levelState a z m = (backwardScan (insertionBlock a ⟨m, hm⟩) (levelState a z (m + 1))).1 := by
  rw [levelState, restWord_eq a m hm, backwardScan_append]
  rfl

/-- At the end, the state is `z` and the choices are those of the chart. -/
theorem levelChoices_self (a z : Equiv.Perm (Fin n)) : levelChoices a z n = scanChoices a z := by
  simp [levelChoices, levelState, restWord_self, backwardScan, scanChoices, insertionWord]

/-- The choices before `m + 1` are those before `m` followed by those on the block of `m`. -/
theorem levelChoices_succ (a z : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) :
    levelChoices a z (m + 1) = levelChoices a z m ++
      (backwardScan (insertionBlock a ⟨m, hm⟩) (levelState a z (m + 1))).2 := by
  rw [levelChoices, insertionWordUpTo_succ a m hm, backwardScan_append, levelChoices,
    levelState_eq a z m hm]

/-- From the state `levelState a z m`, the scan of the letters inserted before `m` ends at the
identity. -/
theorem levelState_scan_eq_one {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (m : ℕ) (hm : m ≤ n) :
    (backwardScan (insertionWordUpTo a m) (levelState a z m)).1 = 1 := by
  have h := backwardScan_fst_eq_one (isReduced_insertionWord a)
    (by rwa [wordProd_insertionWord] : (permutationCoxeterSystem n).BruhatLE z
      ((permutationCoxeterSystem n).wordProd (insertionWord a)))
  rw [insertionWord_eq_append a m hm, backwardScan_append] at h
  exact h

/-- The letters inserted before `m` are below `s_{m-1}`. -/
theorem lt_of_mem_insertionWordUpTo {a : Equiv.Perm (Fin n)} {m : ℕ} {i : Fin (n - 1)}
    (hi : i ∈ insertionWordUpTo a m) : i.val + 1 < m := by
  simp only [insertionWordUpTo, List.mem_flatMap, List.mem_range] at hi
  obtain ⟨j, hj, hij⟩ := hi
  split_ifs at hij with h
  · have := (mem_descBlock hij).2
    simp at this
    omega
  · simp at hij

/-- The product before `m + 1` is the product before `m` times the block of `m`. -/
theorem levelProduct_succ (a z : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) (q : ℕ → Q) :
    levelProduct a z (m + 1) q = levelProduct a z m q *
      factorProd (insertionBlock a ⟨m, hm⟩)
        (backwardScan (insertionBlock a ⟨m, hm⟩) (levelState a z (m + 1))).2
        fun j => q (j + (levelChoices a z m).count false) := by
  rw [levelProduct, levelChoices_succ a z m hm, insertionWordUpTo_succ a m hm]
  exact factorProd_append _ _ _ _ (length_backwardScan _ _) q

/-- At `m = n` the shorter product is the chart. -/
theorem levelProduct_self (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    levelProduct a z n q = chartMatrix a z q := by
  rw [levelProduct, levelChoices_self]
  rfl

end Counting
