module

public import SchubertCounting.Paper.CountingBlockHighScan
public import SchubertCounting.Paper.CountingBlockCrossingScan

/-! # The low state after scanning the high blocks and their crossings -/

@[expose] public section

namespace Counting

/-- Positions of the low block after the earlier high values in the scan. -/
def lowPanelPosition {m n : ℕ} (r : ℕ) (hr : r ≤ m) (i : Fin n) : Fin (m + n) :=
  ⟨r + i.val, by have hi := i.isLt; omega⟩

private theorem backwardScan_preserves_suffix {n : ℕ} (r : ℕ) (word : List (Fin (n - 1)))
    (hWord : ∀ i ∈ word, (letterRight i).val < r)
    (z : Equiv.Perm (Fin n)) (j : Fin n) (hj : r ≤ j.val) :
    (backwardScan word z).1 j = z j := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    have hi := hWord i List.mem_cons_self
    have hL : j ≠ letterLeft i := fun h => by
      have he := congrArg Fin.val h
      change j.val = i.val at he
      change i.val + 1 < r at hi
      omega
    have hR : j ≠ letterRight i := fun h => by
      have he := congrArg Fin.val h
      change j.val = (letterRight i).val at he
      omega
    have hRest := ih (fun i hi => hWord i (List.mem_cons_of_mem _ hi))
    rw [backwardScan_cons, scanStep]
    split_ifs
    · change (backwardScan word z).1 (adjSwap i j) = z j
      rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hL hR]
      exact hRest
    · exact hRest

/-- A high insertion scans its component choices, selects every low-block crossing,
and shifts the low panel left while preserving the high prefix at the next step. -/
theorem scanHighBlock_step {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (r : ℕ) (hr : r + 1 ≤ m)
    (a : Equiv.Perm (Fin (m + n))) (zH : Equiv.Perm (Fin m)) (zL : Equiv.Perm (Fin n))
    (hHigh : ∀ j : Fin m, j.val < r + 1 → a (Fin.castAdd n j) = Fin.addNat (zH j) n)
    (hLow : ∀ i : Fin n,
      a (lowPanelPosition (r + 1) hr i) = Fin.castLE (Nat.le_add_left n m) (zL i)) :
    let j : Fin m := ⟨r, hr⟩
    let word := insertionBlock (Fin.revPerm * u) j
    let native := backwardScan (word.map (castBlockLetter (n := n))) a
    let nativeSmall := backwardScan word zH
    let crossWord := descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)
    let cross := backwardScan crossWord native.1
    native.2 = nativeSmall.2 ∧ cross.2 = List.replicate n true ∧
      (∀ i : Fin m, i.val < r → cross.1 (Fin.castAdd n i) = Fin.addNat (nativeSmall.1 i) n) ∧
      ∀ i : Fin n,
        cross.1 (lowPanelPosition r (Nat.le_of_succ_le hr) i) =
          Fin.castLE (Nat.le_add_left n m) (zL i) := by
  intro j word native nativeSmall crossWord cross
  have hBound (l) (hl : l ∈ word) : (letterRight l).val < r + 1 := by
    unfold word insertionBlock descBlock at hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
    have hk := k.isLt
    change r - 1 - k.val + 1 < r + 1
    change k.val < r - insertPos (Fin.revPerm * u) j at hk
    omega
  have hNative := backwardScan_castBlock_prefix_agreement (r + 1) word hBound a zH hHigh
  have hNativeLow (i : Fin n) : native.1 (lowPanelPosition (r + 1) hr i) =
      Fin.castLE (Nat.le_add_left n m) (zL i) := by
    refine (backwardScan_preserves_suffix (r + 1) _ ?_ a _ ?_).trans (hLow i)
    · intro l hl
      obtain ⟨l', hMem, rfl⟩ := List.mem_map.mp hl
      exact hBound l' hMem
    · change r + 1 ≤ r + 1 + i.val
      omega
  have hHighAt : native.1 (Fin.castAdd n j) = Fin.addNat (nativeSmall.1 j) n :=
    hNative.2 j (Nat.lt_succ_self r)
  have hCrossDominance (x : Fin (m + n)) (hx : (Fin.addNat j n).val - n < x.val)
      (hxj : x ≤ Fin.addNat j n) :
      native.1 x < native.1 ⟨(Fin.addNat j n).val - n, by omega⟩ := by
    have hX : r < x.val := by change r + n - n < x.val at hx; omega
    have hMax : x.val ≤ r + n := hxj
    let i : Fin n := ⟨x.val - (r + 1), by omega⟩
    have hPos : lowPanelPosition (r + 1) hr i = x := by
      apply Fin.ext
      change r + 1 + (x.val - (r + 1)) = x.val
      omega
    have hJ : (⟨(Fin.addNat j n).val - n, by omega⟩ : Fin (m + n)) = Fin.castAdd n j :=
      Fin.ext (Nat.add_sub_cancel _ _)
    have hP := (congrArg (fun x => native.1 x) hPos).symm.trans (hNativeLow i)
    have hQ := (congrArg (fun x => native.1 x) hJ).trans hHighAt
    rw [hP, hQ]
    have hi := (zL i).isLt
    change (zL i).val < (nativeSmall.1 j).val + n
    omega
  have hCrossLow (i : Fin n) :
      cross.1 (lowPanelPosition r (Nat.le_of_succ_le hr) i) =
        Fin.castLE (Nat.le_add_left n m) (zL i) := by
    let p := lowPanelPosition (r + 1) hr i
    have hp : (Fin.addNat j n).val - n < p.val := by
      change r + n - n < r + 1 + i.val
      omega
    have hpj : p ≤ Fin.addNat j n := by
      change r + 1 + i.val ≤ r + n
      have hi := i.isLt
      omega
    have he : (⟨p.val - 1, by have := p.isLt; omega⟩ : Fin (m + n)) =
        lowPanelPosition r (Nat.le_of_succ_le hr) i := by
      apply Fin.ext
      change r + 1 + i.val - 1 = r + i.val
      omega
    have h := backwardScan_descBlock_shift_left (Fin.addNat j n) n (Nat.le_add_left n j.val)
      native.1 hCrossDominance p hp hpj
    rw [he] at h
    exact h.trans (hNativeLow i)
  have hPrev (i : Fin m) (hi : i.val < r) :
      cross.1 (Fin.castAdd n i) = Fin.addNat (nativeSmall.1 i) n := by
    refine (backwardScan_preserves_prefix r crossWord ?_ native.1 (Fin.castAdd n i) hi).trans
      (hNative.2 i (hi.trans (Nat.lt_succ_self r)))
    intro l hl
    unfold crossWord descBlock at hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
    change r ≤ r + n - 1 - k.val
    have hk := k.isLt
    omega
  refine ⟨hNative.1, ?_, hPrev, hCrossLow⟩
  change (backwardScan (descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)) native.1).2 = _
  rw [backwardScan_descBlock_all_selected (Fin.addNat j n) n _ native.1 hCrossDominance]

/-- After scanning the high insertion blocks, the low entries are the original
low-block state in its original order. Each selected crossing moves that panel one
place to the left. -/
theorem scanHighBlock_low_state {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ m)
    (a : Equiv.Perm (Fin (m + n))) (zH : Equiv.Perm (Fin m)) (zL : Equiv.Perm (Fin n))
    (hHigh : ∀ j : Fin m, j.val < r → a (Fin.castAdd n j) = Fin.addNat (zH j) n)
    (hLow : ∀ i : Fin n, a (lowPanelPosition r hr i) = Fin.castLE (Nat.le_add_left n m) (zL i)) :
    ∀ i : Fin n, (scanHighBlock u n r hr a).1 (Fin.castLE (Nat.le_add_left n m) i) =
      Fin.castLE (Nat.le_add_left n m) (zL i) := by
  induction r generalizing a zH with
  | zero =>
    intro i
    have hPos : lowPanelPosition 0 hr i = Fin.castLE (Nat.le_add_left n m) i :=
      Fin.ext (Nat.zero_add _)
    simpa only [scanHighBlock, hPos] using hLow i
  | succ r ih =>
    let j : Fin m := ⟨r, hr⟩
    let word := insertionBlock (Fin.revPerm * u) j
    let native := backwardScan (word.map (castBlockLetter (n := n))) a
    let nativeSmall := backwardScan word zH
    let crossWord := descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)
    let cross := backwardScan crossWord native.1
    obtain ⟨-, -, hPrev, hCrossLow⟩ := scanHighBlock_step u r hr a zH zL hHigh hLow
    intro i
    change (scanHighBlock u n r (Nat.le_of_succ_le hr) cross.1).1 (Fin.castLE _ i) = _
    exact ih (Nat.le_of_succ_le hr) cross.1 nativeSmall.1 hPrev hCrossLow i

/-- For an opposite block-sum state the low-block suffix assembled by the scan starts the low word
at exactly that block's own opposite. -/
theorem highInsertionWord_low_state {m n : ℕ}
    (u w : Equiv.Perm (Fin m)) (U W : Equiv.Perm (Fin n)) (i : Fin n) :
    (backwardScan (highInsertionWord u U m le_rfl) (Fin.revPerm * blockSumPerm w W)).1
        (Fin.castLE (Nat.le_add_left n m) i) =
      Fin.castLE (Nat.le_add_left n m) (((Fin.revPerm : Equiv.Perm (Fin n)) * W) i) := by
  rw [← scanHighBlock_state_eq u U m le_rfl]
  apply scanHighBlock_low_state u m le_rfl _
    ((Fin.revPerm : Equiv.Perm (Fin m)) * w) ((Fin.revPerm : Equiv.Perm (Fin n)) * W)
  · intro j _
    exact opposite_blockSum_left w W j
  · intro j
    exact opposite_blockSum_right w W j

end Counting
