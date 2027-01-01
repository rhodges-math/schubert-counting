module

public import SchubertCounting.Paper.CountingBlockHighScan

/-! # Backwards scan across a block boundary -/

@[expose] public section

namespace Counting

private theorem backwardScan_append_singleton {n : ℕ} (word : List (Fin (n - 1)))
    (i : Fin (n - 1)) (z : Equiv.Perm (Fin n)) :
    backwardScan (word ++ [i]) z =
      ((backwardScan word (scanStep i (z, [])).1).1,
        (backwardScan word (scanStep i (z, [])).1).2 ++ (scanStep i (z, [])).2) := by
  exact backwardScan_append_parts word [i] z

private theorem descBlock_succ_split {n : ℕ} (j : Fin n) (d : ℕ) (hd : d + 1 ≤ j.val) :
    descBlock j (d + 1) hd =
      descBlock j d (by omega) ++ [⟨j.val - 1 - d, by omega⟩] := by
  rw [descBlock, List.ofFn_succ', List.concat_eq_append, descBlock]
  rfl

/-- In a descending insertion block, backwards scanning starts from the left end
of the interval. If that entry is greater than every following entry through the
right end, every exchange is selected and the state is multiplied by the inverse
of the whole word. -/
theorem backwardScan_descBlock_all_selected {n : ℕ} (j : Fin n) (d : ℕ) (hd : d ≤ j.val)
    (a : Equiv.Perm (Fin n))
    (h : ∀ x : Fin n, j.val - d < x.val → x ≤ j → a x < a ⟨j.val - d, by omega⟩) :
    backwardScan (descBlock j d hd) a =
      (a * (wordPerm (descBlock j d hd))⁻¹, List.replicate d true) := by
  induction d generalizing a with
  | zero => simp [descBlock, backwardScan, wordPerm]
  | succ d ih =>
    let i : Fin (n - 1) := ⟨j.val - 1 - d, by omega⟩
    let left : Fin n := ⟨j.val - (d + 1), by omega⟩
    let next : Fin n := ⟨j.val - d, by omega⟩
    have hl : letterLeft i = left := by
      apply Fin.ext
      change j.val - 1 - d = j.val - (d + 1)
      omega
    have hr : letterRight i = next := by
      apply Fin.ext
      change j.val - 1 - d + 1 = j.val - d
      omega
    have hstep : a (letterRight i) < a (letterLeft i) := by
      rw [hl, hr]
      exact h next (by change j.val - (d + 1) < j.val - d; omega)
        (by change j.val - d ≤ j.val; omega)
    let b := a * adjSwap i
    have hSingle : scanStep i (a, []) = (b, [true]) := by
      rw [scanStep, ite_eq_left hstep]
    have hRest (x : Fin n) (hx : j.val - d < x.val) (hxj : x ≤ j) :
        b x < b ⟨j.val - d, by omega⟩ := by
      have hL : x ≠ letterLeft i := fun he => by
        rw [hl] at he
        have hPos := congrArg Fin.val he
        change x.val = j.val - (d + 1) at hPos
        omega
      have hR : x ≠ letterRight i := fun he => by
        rw [hr] at he
        have hPos := congrArg Fin.val he
        change x.val = j.val - d at hPos
        omega
      have hNext : adjSwap i next = left := by
        rw [← hr, ← hl, adjSwap, Equiv.swap_apply_right]
      change a (adjSwap i x) < a (adjSwap i next)
      rw [hNext, show adjSwap i x = x from Equiv.swap_apply_of_ne_of_ne hL hR]
      exact h x (by omega) hxj
    rw [descBlock_succ_split, backwardScan_append_singleton,
      show scanStep i (a, []) = (b, [true]) from hSingle,
      ih (by omega) b hRest, wordPerm_append, wordPerm_singleton, mul_inv_rev]
    have hInv : (adjSwap i)⁻¹ = adjSwap i := by rw [adjSwap, Equiv.swap_inv]
    have hRep : List.replicate d true ++ [true] = List.replicate (d + 1) true := by
      rw [List.replicate_add]
      rfl
    rw [hRep, hInv]
    change (a * adjSwap i * (wordPerm (descBlock j d (by omega)))⁻¹, _) = _
    rw [mul_assoc]

/-- A selected crossing block moves each of its low entries one place left and
preserves their relative order. -/
theorem backwardScan_descBlock_shift_left {n : ℕ} (j : Fin n) (d : ℕ) (hd : d ≤ j.val)
    (a : Equiv.Perm (Fin n))
    (h : ∀ x : Fin n, j.val - d < x.val → x ≤ j → a x < a ⟨j.val - d, by omega⟩)
    (x : Fin n) (hx : j.val - d < x.val) (hxj : x ≤ j) :
    (backwardScan (descBlock j d hd) a).1 ⟨x.val - 1, by omega⟩ = a x := by
  rw [backwardScan_descBlock_all_selected j d hd a h]
  change a ((wordPerm (descBlock j d hd))⁻¹ ⟨x.val - 1, by omega⟩) = a x
  have he : wordPerm (descBlock j d hd) x = ⟨x.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [descBlock_prod_apply]
    have hne : x.val ≠ j.val - d := fun h => (ne_of_gt hx) h
    simp [hne, hx, show x.val ≤ j.val from hxj]
  rw [← he]
  change a ((wordPerm (descBlock j d hd)).symm (wordPerm (descBlock j d hd) x)) = _
  rw [Equiv.symm_apply_apply]

end Counting
