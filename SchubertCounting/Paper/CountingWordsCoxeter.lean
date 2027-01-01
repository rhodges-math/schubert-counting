module

public import SchubertCounting.Paper.CountingWordsInsertion
public import SchubertCounting.BruhatIntervals.Permutations.Size
public import SchubertCounting.BruhatIntervals.Permutations.Bruhat

/-!
# The insertion word is reduced

The symmetric group `S_n` carries the Coxeter system `permutationCoxeterSystem n` of adjacent
transpositions. Its simple reflections are the transpositions `s_i` (`simple_eq_adjSwap`), and
`s_i` is a right descent of `w` exactly when the letters of `w` in positions `i, i + 1` are in
decreasing order (`isRightDescent_iff_letters`).

Each letter of the insertion word moves the inserted letter `j` left past a smaller letter, so
the length grows by one at every letter. Hence the insertion word of `a` is a reduced word for
`a` (`isReduced_insertionWord`).
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- The simple reflections of `S_n` are the adjacent transpositions. -/
theorem simple_eq_adjSwap (i : Fin (n - 1)) :
    (permutationCoxeterSystem n).simple i = adjSwap i := by
  cases n with
  | zero => exact i.elim0
  | succ m => rw [permutationCoxeterSystem_simple]; rfl

/-- `s_i` is a right descent of `w` exactly when the letters of `w` in positions `i, i + 1` are
in decreasing order. -/
theorem isRightDescent_iff_letters (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    (permutationCoxeterSystem n).IsRightDescent w i ↔ w (letterRight i) < w (letterLeft i) := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact TypeA.isRightDescent_iff m w i

/-- The Coxeter product of a word is its product of adjacent transpositions. -/
theorem wordProd_eq_wordPerm (word : List (Fin (n - 1))) :
    (permutationCoxeterSystem n).wordProd word = wordPerm word := by
  rw [CoxeterSystem.wordProd, wordPerm]
  congr 1
  exact List.map_congr_left fun i _ => simple_eq_adjSwap i

/-- Appending letters that are ascents, each of the product before it, adds their number to
the length. -/
theorem length_wordProd_append_of_ascents (u v : List (Fin (n - 1)))
    (h : ∀ t (ht : t < v.length), wordPerm (u ++ v.take t) (letterLeft v[t]) <
      wordPerm (u ++ v.take t) (letterRight v[t])) :
    (permutationCoxeterSystem n).length ((permutationCoxeterSystem n).wordProd (u ++ v)) =
      (permutationCoxeterSystem n).length ((permutationCoxeterSystem n).wordProd u) +
        v.length := by
  set cs := permutationCoxeterSystem n
  induction v generalizing u with
  | nil => simp
  | cons i v ih =>
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
    have hstep : cs.length (cs.wordProd (u ++ [i])) = cs.length (cs.wordProd u) + 1 := by
      rw [cs.wordProd_append, cs.wordProd_singleton, ← cs.not_isRightDescent_iff,
        isRightDescent_iff_letters, wordProd_eq_wordPerm]
      exact not_lt.mpr h0.le
    have hrest := ih (u ++ [i]) fun t ht => by
      have := h (t + 1) (by simp; omega)
      simpa [List.take_succ_cons] using this
    rw [show u ++ i :: v = (u ++ [i]) ++ v by simp, hrest, hstep, List.length_cons]
    omega

/-- Taking the first letters of a descending block gives a shorter descending block. -/
theorem take_descBlock (j : Fin n) (c t : ℕ) (hc : c ≤ j.val) (ht : t ≤ c) :
    (descBlock j c hc).take t = descBlock j t (ht.trans hc) := by
  apply List.ext_getElem
  · simp [length_descBlock, ht]
  · intro k h1 h2
    simp [descBlock]

/-- After inserting the letters below `m`, the positions below `m` carry letters below `m`. -/
theorem wordPerm_insertionWordUpTo_lt (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n)
    (x : Fin n) (hx : x.val < m) : (wordPerm (insertionWordUpTo a m) x).val < m := by
  by_contra hv
  set v := wordPerm (insertionWordUpTo a m) x
  have hfix : wordPerm (insertionWordUpTo a m) v = v :=
    wordPerm_insertionWordUpTo a m hm v v (by simp [restrictPos, hv])
  have := (wordPerm (insertionWordUpTo a m)).injective (hfix.trans rfl)
  rw [this] at hv
  exact hv hx

/-- After inserting the letters below `m`, the letter `m` is still in position `m`. -/
theorem wordPerm_insertionWordUpTo_self (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) :
    wordPerm (insertionWordUpTo a m) ⟨m, hm⟩ = ⟨m, hm⟩ :=
  wordPerm_insertionWordUpTo a m hm.le _ _ (by simp [restrictPos])

/-- Each letter of a descending block `s_{m-1} ⋯` appended after inserting the letters below
`m` is an ascent: it moves the letter `m` left past a smaller letter. -/
theorem ascent_descBlock (a : Equiv.Perm (Fin n)) (m : ℕ) (hmn : m < n) (c : ℕ) (hc : c ≤ m)
    (t : ℕ) (ht : t < (descBlock (⟨m, hmn⟩ : Fin n) c hc).length) :
    wordPerm (insertionWordUpTo a m ++ (descBlock ⟨m, hmn⟩ c hc).take t)
        (letterLeft (descBlock ⟨m, hmn⟩ c hc)[t]) <
      wordPerm (insertionWordUpTo a m ++ (descBlock ⟨m, hmn⟩ c hc).take t)
        (letterRight (descBlock ⟨m, hmn⟩ c hc)[t]) := by
  rw [length_descBlock] at ht
  have htm : t ≤ m := by omega
  rw [take_descBlock _ _ _ _ ht.le, wordPerm_append, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hl := descBlock_prod_apply (⟨m, hmn⟩ : Fin n) t htm
    (letterLeft (descBlock ⟨m, hmn⟩ c hc)[t])
  have hr := descBlock_prod_apply (⟨m, hmn⟩ : Fin n) t htm
    (letterRight (descBlock ⟨m, hmn⟩ c hc)[t])
  have hl' : wordPerm (descBlock ⟨m, hmn⟩ t htm) (letterLeft (descBlock ⟨m, hmn⟩ c hc)[t]) =
      ⟨m - 1 - t, by omega⟩ := by
    apply Fin.ext
    rw [hl]
    simp only [descBlock, List.getElem_ofFn, letterLeft]
    split_ifs <;> omega
  have hr' : wordPerm (descBlock ⟨m, hmn⟩ t htm) (letterRight (descBlock ⟨m, hmn⟩ c hc)[t]) =
      ⟨m, hmn⟩ := by
    apply Fin.ext
    rw [hr]
    simp only [descBlock, List.getElem_ofFn, letterRight]
    split_ifs <;> omega
  rw [hl', hr', wordPerm_insertionWordUpTo_self a m hmn, Fin.lt_def]
  exact wordPerm_insertionWordUpTo_lt a m hmn.le _ (by simp only; omega)

/-- The insertion word after the letters below `m` is reduced. -/
theorem length_insertionWordUpTo (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    (permutationCoxeterSystem n).length
        ((permutationCoxeterSystem n).wordProd (insertionWordUpTo a m)) =
      (insertionWordUpTo a m).length := by
  induction m with
  | zero => simp [insertionWordUpTo]
  | succ m ih =>
    have hmn : m < n := by omega
    rw [insertionWordUpTo_succ a m hmn, length_wordProd_append_of_ascents, ih (by omega),
      List.length_append]
    exact ascent_descBlock a m hmn _ (by simp)

/-- **The insertion word is a reduced word for `a`.** -/
theorem isReduced_insertionWord (a : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).IsReduced (insertionWord a) :=
  length_insertionWordUpTo a n le_rfl

/-- The insertion word has product `a` in the Coxeter system of `S_n`. -/
theorem wordProd_insertionWord (a : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).wordProd (insertionWord a) = a := by
  rw [wordProd_eq_wordPerm, wordPerm_insertionWord]

/-- The insertion word of `a` has `ℓ(a)` letters. -/
theorem length_insertionWord (a : Equiv.Perm (Fin n)) :
    (insertionWord a).length = (permutationCoxeterSystem n).length a := by
  rw [← (isReduced_insertionWord a).eq, wordProd_insertionWord]

end Counting
