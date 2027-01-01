module

public import SchubertCounting.Paper.CountingSpanInsertionWords
public import SchubertCounting.Paper.CountingWordsCoxeter

/-! # The row order at each step of the reversing insertion word -/

@[expose] public section

namespace Counting

open Equiv

variable {n : ℕ}

local notation "revWord" => insertionWord (Fin.revPerm : Equiv.Perm (Fin n))
local notation "revPrefix" => insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n))

/-- Every insertion word up to an earlier stage is a prefix of a later stage. -/
theorem insertionWordUpTo_append (a : Equiv.Perm (Fin n)) {u v : ℕ}
    (huv : u ≤ v) (hvn : v ≤ n) :
    ∃ t, insertionWordUpTo a v = insertionWordUpTo a u ++ t := by
  induction v with
  | zero =>
      have hu : u = 0 := Nat.eq_zero_of_le_zero huv
      exact ⟨[], by rw [hu, List.append_nil]⟩
  | succ v ih =>
      rcases Nat.eq_or_lt_of_le huv with rfl | hlt
      · exact ⟨[], (List.append_nil _).symm⟩
      · obtain ⟨t, ht⟩ := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hvn)
        have hv : v < n := Nat.lt_of_succ_le hvn
        exact ⟨t ++ insertionBlock a
            ⟨v, hv⟩, by rw [insertionWordUpTo_succ a v hv, ht, List.append_assoc]⟩

/-- At an intermediate stage of row reversal, the initial segment is reversed
and the remaining rows are still in identity order. -/
theorem wordPerm_reversalPrefix_apply (s : ℕ) (hs : s ≤ n) (i : Fin n) :
    (wordPerm (revPrefix s) i).val = if i.val < s then s - 1 - i.val else i.val := by
  induction s generalizing i with
  | zero => simp [insertionWordUpTo, wordPerm]
  | succ s ih =>
      have hsn : s < n := Nat.lt_of_succ_le hs
      rw [insertionWordUpTo_succ _ _ hsn, insertionBlock_rev, wordPerm_append, Equiv.Perm.mul_apply,
        ih (Nat.le_of_succ_le hs), descBlock_prod_apply]
      dsimp only
      split_ifs <;> omega

/-- The prefix after `t` exchanges while inserting the row `j`. -/
theorem take_reversal_stage (j : Fin n) (t : ℕ) (ht : t ≤ j.val) :
    (revWord).take ((revPrefix j.val).length + t) =
      revPrefix j.val ++ descBlock j t ht := by
  obtain ⟨s, hs⟩ := insertionWordUpTo_append
    (Fin.revPerm : Equiv.Perm (Fin n)) j.isLt le_rfl
  change (revPrefix n).take _ = _
  rw [hs, insertionWordUpTo_succ _ _ j.isLt, insertionBlock_rev]
  have hTake : (revPrefix j.val).length + t ≤
      (revPrefix j.val ++ descBlock j j.val le_rfl).length := by
    rw [List.length_append, length_descBlock]
    exact Nat.add_le_add_left ht _
  rw [List.take_append_of_le_length hTake, List.take_length_add_append,
    take_descBlock j j.val t le_rfl ht]

/-- An index of the reversing word belongs to the descending block for a uniquely
positioned current stage, with a step strictly within that block. -/
theorem exists_reversalStage_of_index (i : Fin (revWord).length) :
    ∃ (j : Fin n) (t : Fin j.val), i.val = (revPrefix j.val).length + t.val := by
  have hStage (s : ℕ) (hs : s ≤ n) (hi : i.val < (revPrefix s).length) :
      ∃ (j : Fin n) (t : Fin j.val), i.val = (revPrefix j.val).length + t.val := by
    induction s with
    | zero => simp [insertionWordUpTo] at hi
    | succ s ih =>
        have hsn : s < n := Nat.lt_of_succ_le hs
        by_cases h : i.val < (revPrefix s).length
        · exact ih (Nat.le_of_succ_le hs) h
        · rw [insertionWordUpTo_succ _ _ hsn, insertionBlock_rev, List.length_append,
            length_descBlock] at hi
          let j : Fin n := ⟨s, hsn⟩
          have hl : i.val < (revPrefix s).length + s := hi
          let t : Fin j.val := ⟨i.val - (revPrefix s).length, by change _ < s; omega⟩
          refine ⟨j, t, ?_⟩
          change i.val = (revPrefix s).length + (i.val - (revPrefix s).length)
          omega
  exact hStage n le_rfl i.isLt

/-- The simple reflection at the given stage has index `j - 1 - t`. -/
theorem reversalStage_letter (j : Fin n) (t : Fin j.val) :
    let i := (revPrefix j.val).length + t.val
    ∃ hi : i < (revWord).length, ((revWord)[i]'hi).val = j.val - 1 - t.val := by
  intro i
  have hBefore := take_reversal_stage j t.val t.isLt.le
  have hAfter := take_reversal_stage j (t.val + 1) t.isLt
  have hi : i < (revWord).length := by
    have h := congrArg List.length hAfter
    simp only [List.length_take, List.length_append, length_descBlock] at h
    dsimp only [i]
    omega
  refine ⟨hi, ?_⟩
  have hAdd : descBlock j (t.val + 1) t.isLt =
      descBlock j t.val t.isLt.le ++
          [⟨j.val - 1 - t.val, by have := j.isLt; have := t.isLt; omega⟩] := by
    simp only [descBlock, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
  have he := List.take_succ_eq_append_getElem hi
  change (revWord).take ((revPrefix j.val).length + t.val + 1) = _ at he
  rw [Nat.add_assoc, hAfter, hAdd, ← List.append_assoc, ← hBefore] at he
  have hSingle := List.append_right_injective ((revWord).take i) he
  exact (congrArg Fin.val (List.singleton_inj.mp hSingle)).symm

/-- The row reached by the advancing label is the row being inserted.
Earlier positions read the preceding rows in reverse order. -/
theorem reversalStage_perm_apply (j : Fin n) (t : ℕ) (ht : t ≤ j.val)
    (i : Fin n) (hi : i.val ≤ j.val - t) :
    (wordPerm ((revWord).take ((revPrefix j.val).length + t)) i).val =
      if i.val = j.val - t then j.val else j.val - 1 - i.val := by
  rw [take_reversal_stage j t ht, wordPerm_append, Equiv.Perm.mul_apply,
    wordPerm_reversalPrefix_apply _ j.isLt.le, descBlock_prod_apply]
  split_ifs <;> omega

end Counting
