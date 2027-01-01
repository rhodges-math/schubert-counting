module

public import SchubertCounting.Paper.CountingPrimeDescShear

/-!
# The insertion word as a list of numbers

A concatenation of blocks `h j 0, …, h j (c j - 1)` over `j < m` is the list whose entry `t`
lies in the block `j = bidx c m t` (the number of blocks ending at or before `t`), at offset
`t - bstart c j` (`Counting.PrimeChart.flatMap_range_map`). For the insertion word of `a`
(§2.4) the block of `j` is `s_{j-1} ⋯ s_i` with `i` the insertion position of `j`, the number of
`y < j` with `a⁻¹(y) < a⁻¹(j)`. So the letters of the insertion word are explicit numbers
(`Counting.PrimeChart.insertionWord_map_val`), computed from `a⁻¹` by counting.
-/

@[expose] public section

namespace Counting.PrimeChart

open Finset

/-- The start of block `j`: the total size of the blocks before it. -/
def bstart (c : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range j, c k

/-- The block of entry `t` among the first `m` blocks: the number of blocks ending at or before
`t`. -/
def bidx (c : ℕ → ℕ) (m t : ℕ) : ℕ := ((range m).filter fun j => bstart c (j + 1) ≤ t).card

/-- The start of the next block is the start of this one plus its size. -/
theorem bstart_succ (c : ℕ → ℕ) (j : ℕ) : bstart c (j + 1) = bstart c j + c j :=
  sum_range_succ c j

/-- The starts of the blocks increase. -/
theorem bstart_mono (c : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : bstart c i ≤ bstart c j :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- Counting one more block in `bidx`. -/
theorem bidx_succ (c : ℕ → ℕ) (m t : ℕ) :
    bidx c (m + 1) t = bidx c m t + if bstart c (m + 1) ≤ t then 1 else 0 := by
  unfold bidx
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => by simp at hm)]
  · rw [add_zero]

/-- An entry before the end of the first `m` blocks lies in one of them. -/
theorem bidx_of_lt (c : ℕ → ℕ) {m t : ℕ} (ht : t < bstart c m) :
    bidx c (m + 1) t = bidx c m t := by
  have h1 := bstart_mono c (Nat.le_add_right m 1)
  have h2 : ¬ bstart c (m + 1) ≤ t := by omega
  rw [bidx_succ, ite_eq_right h2, add_zero]

/-- The entries of block `m` lie in block `m`. -/
theorem bidx_block (c : ℕ → ℕ) {m s : ℕ} (hs : s < c m) :
    bidx c (m + 1) (bstart c m + s) = m := by
  have h2 : ¬ bstart c (m + 1) ≤ bstart c m + s := by rw [bstart_succ]; omega
  have hall : ∀ j ∈ range m, bstart c (j + 1) ≤ bstart c m + s := fun j hj =>
    (bstart_mono c (mem_range.1 hj)).trans (Nat.le_add_right _ _)
  rw [bidx_succ, ite_eq_right h2, add_zero, bidx, filter_true_of_mem hall, card_range]

/-- **Concatenated blocks as one list.** -/
theorem flatMap_range_map {α : Type*} (c : ℕ → ℕ) (h : ℕ → ℕ → α) : ∀ m,
    (List.range m).flatMap (fun j => (List.range (c j)).map (h j)) =
      (List.range (bstart c m)).map fun t => h (bidx c m t) (t - bstart c (bidx c m t))
  | 0 => by simp [bstart]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_map c h m, bstart_succ,
      List.range_add, List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    · refine List.map_congr_left fun t ht => ?_
      rw [bidx_of_lt c (List.mem_range.1 ht)]
    · refine List.map_congr_left fun s hs => ?_
      simp only [Function.comp_apply, bidx_block c (List.mem_range.1 hs), Nat.add_sub_cancel_left]

variable {n : ℕ}

/-- The insertion position of `j`, from the values `ai y = a⁻¹(y)`. -/
def insP (ai : ℕ → ℕ) (j : ℕ) : ℕ := ((range j).filter fun y => ai y < ai j).card

/-- The size `j - i` of the block of `j`. -/
def blen (n : ℕ) (ai : ℕ → ℕ) (j : ℕ) : ℕ := if j < n then j - insP ai j else 0

/-- The length of the insertion word. -/
def wlen (n : ℕ) (ai : ℕ → ℕ) : ℕ := bstart (blen n ai) n

/-- **The letter `t` of the insertion word.** -/
def wlet (n : ℕ) (ai : ℕ → ℕ) (t : ℕ) : ℕ :=
  bidx (blen n ai) n t - 1 - (t - bstart (blen n ai) (bidx (blen n ai) n t))

/-- Counting elements of `Fin n` below `j` equals counting numbers below `j`. -/
theorem card_fin_filter (j : ℕ) (hj : j ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun y : Fin n => y.val < j ∧ P y.val).card = ((range j).filter P).card := by
  refine card_bij (fun y _ => y.val) (fun y hy => ?_) (fun y _ y' _ h => Fin.ext h)
    (fun k hk => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hy
    exact mem_filter.2 ⟨mem_range.2 hy.1, hy.2⟩
  · simp only [mem_filter, mem_range] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩

/-- The insertion position computed from the values of `a⁻¹` is the insertion position of `a`. -/
theorem insP_eq (a : Equiv.Perm (Fin n)) {ai : ℕ → ℕ}
    (hai : ∀ y (h : y < n), ai y = (a.symm ⟨y, h⟩).val) (j : Fin n) :
    insP ai j = insertPos a j := by
  unfold insertPos insP
  rw [← card_fin_filter j.val j.isLt.le]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def, hai y.val y.isLt, hai j.val j.isLt]

/-- **The letters of the insertion word.** -/
theorem insertionWord_map_val (a : Equiv.Perm (Fin n)) {ai : ℕ → ℕ}
    (hai : ∀ y (h : y < n), ai y = (a.symm ⟨y, h⟩).val) :
    (insertionWord a).map Fin.val = (List.range (wlen n ai)).map (wlet n ai) := by
  rw [wlen]
  unfold wlet
  rw [← flatMap_range_map (blen n ai) (fun j s => j - 1 - s) n, insertionWord,
    insertionWordUpTo, List.map_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  have hj' := List.mem_range.1 hj
  rw [dite_eq_left hj', blen, ite_eq_left hj', insertionBlock, descBlock, insP_eq a hai ⟨j, hj'⟩]
  refine List.ext_getElem (by simp) fun t h1 h2 => ?_
  simp

/-- The length of the insertion word. -/
theorem length_insertionWord (a : Equiv.Perm (Fin n)) {ai : ℕ → ℕ}
    (hai : ∀ y (h : y < n), ai y = (a.symm ⟨y, h⟩).val) :
    (insertionWord a).length = wlen n ai := by
  rw [← List.length_map (f := Fin.val), insertionWord_map_val a hai, List.length_map,
    List.length_range]

end Counting.PrimeChart
