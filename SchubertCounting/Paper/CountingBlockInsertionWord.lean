module

public import SchubertCounting.Paper.CountingBlockInsertion

/-! # The insertion word of an opposite block sum -/

@[expose] public section

namespace Counting

private theorem insertionWordUpTo_eq_flatten {n : ℕ}
    (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    insertionWordUpTo a m =
      (List.ofFn fun i : Fin m => insertionBlock a (Fin.castLE hm i)).flatten := by
  induction m with
  | zero => simp [insertionWordUpTo]
  | succ m ih =>
    have hm' : m < n := hm
    rw [insertionWordUpTo_succ a m hm', ih hm'.le, List.ofFn_succ',
      List.concat_eq_append, List.flatten_concat]
    rfl

private theorem insertionWord_eq_flatten {n : ℕ} (a : Equiv.Perm (Fin n)) :
    insertionWord a = (List.ofFn fun i : Fin n => insertionBlock a i).flatten :=
  insertionWordUpTo_eq_flatten a n le_rfl

/-- The insertion word begins with the component word on low values. Each successive
high insertion consists of its crossings through the low block followed by its
component insertion word on earlier high values. -/
theorem insertionWord_opposite_blockSum {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) :
    insertionWord (Fin.revPerm * blockSumPerm u U) =
      (insertionWord (Fin.revPerm * U)).map
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_left n m) 1)) ++
      (List.ofFn fun j : Fin m =>
        descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val) ++
          (insertionBlock (Fin.revPerm * u) j).map
            (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right m n) 1))).flatten := by
  let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
  change insertionWord a = _
  rw [insertionWord_eq_flatten a, List.ofFn_congr (Nat.add_comm m n), List.ofFn_add,
    List.flatten_append]
  apply congrArg₂ (· ++ ·)
  · rw [insertionWord_eq_flatten (Fin.revPerm * U), List.map_flatten, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact insertionBlock_opposite_blockSum_low u U j
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    have he : Fin.cast (Nat.add_comm m n).symm (Fin.natAdd n j) = Fin.addNat j n :=
      Fin.ext (Nat.add_comm n j.val)
    rw [he]
    exact insertionBlock_opposite_blockSum_high u U j

end Counting
