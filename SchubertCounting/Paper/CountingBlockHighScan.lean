module

public import SchubertCounting.Paper.CountingBlockScanPrefix

/-! # Component decisions in the high part of the opposite block-sum scan -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

/-- Scan the right word first, then the left word, retaining both lists of choices. -/
theorem backwardScan_append_parts {n : ℕ} (u v : List (Fin (n - 1)))
    (z : Equiv.Perm (Fin n)) :
    backwardScan (u ++ v) z =
      ((backwardScan u (backwardScan v z).1).1,
        (backwardScan u (backwardScan v z).1).2 ++ (backwardScan v z).2) := by
  induction u with
  | nil => simp [backwardScan]
  | cons i u ih =>
    simp only [List.cons_append, backwardScan_cons, ih]
    rw [scanStep, scanStep]
    split_ifs <;> rfl

private theorem right_le_of_mem_insertionBlock {m : ℕ} (a : Equiv.Perm (Fin m)) (j : Fin m)
    {i : Fin (m - 1)} (h : i ∈ insertionBlock a j) : (letterRight i).val ≤ j.val := by
  unfold insertionBlock descBlock at h
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
  have hk := k.isLt
  change j.val - 1 - k.val + 1 ≤ j.val
  omega

private theorem ge_of_mem_crossingBlock {m n : ℕ} (j : Fin m)
    {i : Fin (m + n - 1)} (h : i ∈ descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)) :
    j.val ≤ i.val := by
  unfold descBlock at h
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
  have hk := k.isLt
  change j.val ≤ j.val + n - 1 - k.val
  omega

/-- Scan the high insertion blocks backwards. After each component insertion block,
scan its crossings through the low block and retain only the component decisions. -/
def scanHighBlock {m : ℕ} (u : Equiv.Perm (Fin m)) (n : ℕ) :
    (r : ℕ) → r ≤ m → Equiv.Perm (Fin (m + n)) → Equiv.Perm (Fin (m + n)) × List Bool
  | 0, _, z => (z, [])
  | r + 1, hr, z =>
    let j : Fin m := ⟨r, hr⟩
    let word := insertionBlock (Fin.revPerm * u) j
    let native := backwardScan (word.map (castBlockLetter (n := n))) z
    let cross := backwardScan (descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)) native.1
    let earlier := scanHighBlock u n r (Nat.le_of_succ_le hr) cross.1
    (earlier.1, earlier.2 ++ native.2)

/-- The suffix of the insertion word built by inserting the first `r` high values. -/
def highInsertionWord {m n : ℕ} (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n))
    (r : ℕ) (hr : r ≤ m) : List (Fin (m + n - 1)) :=
  (List.ofFn fun i : Fin r =>
    insertionBlock (Fin.revPerm * blockSumPerm u U) (Fin.addNat (Fin.castLE hr i) n)).flatten

/-- The next high insertion contributes its crossing word and its component word. -/
theorem highInsertionWord_succ {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (r : ℕ) (hr : r + 1 ≤ m) :
    let j : Fin m := ⟨r, hr⟩
    highInsertionWord u U (r + 1) hr =
      highInsertionWord u U r (Nat.le_of_succ_le hr) ++
        descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val) ++
          (insertionBlock (Fin.revPerm * u) j).map (castBlockLetter (n := n)) := by
  intro j
  unfold highInsertionWord
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_concat]
  change _ ++ insertionBlock (Fin.revPerm * blockSumPerm u U) (Fin.addNat j n) = _
  rw [insertionBlock_opposite_blockSum_high, List.append_assoc]
  rfl

/-- Reading only the component decisions gives the same full permutation state as
scanning the suffix, including the crossings. -/
theorem scanHighBlock_state_eq {m n : ℕ} (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n))
    (r : ℕ) (hr : r ≤ m) (a : Equiv.Perm (Fin (m + n))) :
    (scanHighBlock u n r hr a).1 = (backwardScan (highInsertionWord u U r hr) a).1 := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    let j : Fin m := ⟨r, hr⟩
    let word := insertionBlock (Fin.revPerm * u) j
    let native := backwardScan (word.map (castBlockLetter (n := n))) a
    let crossWord := descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)
    let cross := backwardScan crossWord native.1
    rw [highInsertionWord_succ, backwardScan_append_parts, backwardScan_append_parts]
    exact ih (Nat.le_of_succ_le hr) cross.1

end Counting
