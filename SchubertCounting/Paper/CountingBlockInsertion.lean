module

public import SchubertCounting.Paper.CountingBlockChartPattern

/-! # Insertion blocks for opposites of a block sum -/

@[expose] public section

namespace Counting

private theorem opposite_blockSum_symm_low {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (j : Fin n) :
    ((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm u U).symm
      (Fin.castLE (Nat.le_add_left n m) j) =
      Fin.natAdd m (((Fin.revPerm : Equiv.Perm (Fin n)) * U).symm j) := by
  let A : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
  let B : Equiv.Perm (Fin n) := Fin.revPerm * U
  change A.symm (Fin.castLE (Nat.le_add_left n m) j) = Fin.natAdd m (B.symm j)
  apply A.injective
  rw [Equiv.apply_symm_apply]
  change Fin.castLE (Nat.le_add_left n m) j =
    ((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm u U) (Fin.natAdd m (B.symm j))
  rw [opposite_blockSum_right]
  exact congrArg (Fin.castLE (Nat.le_add_left n m)) (B.apply_symm_apply j).symm

private theorem opposite_blockSum_symm_high {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (j : Fin m) :
    ((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm u U).symm (Fin.addNat j n) =
      Fin.castAdd n (((Fin.revPerm : Equiv.Perm (Fin m)) * u).symm j) := by
  let A : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
  let B : Equiv.Perm (Fin m) := Fin.revPerm * u
  change A.symm (Fin.addNat j n) = Fin.castAdd n (B.symm j)
  apply A.injective
  rw [Equiv.apply_symm_apply]
  change Fin.addNat j n =
    ((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm u U) (Fin.castAdd n (B.symm j))
  rw [opposite_blockSum_left]
  exact congrArg (fun i => Fin.addNat i n) (B.apply_symm_apply j).symm

/-- For a low value, the insertion position is its original position within the
second block. -/
theorem insertPos_opposite_blockSum_low {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (j : Fin n) :
    insertPos (Fin.revPerm * blockSumPerm u U) (Fin.castLE (Nat.le_add_left n m) j) =
      insertPos (Fin.revPerm * U) j := by
  classical
  unfold insertPos
  symm
  refine Finset.card_bij (fun i _ => Fin.castLE (Nat.le_add_left n m) i) ?_ ?_ ?_
  · intro i h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE,
      opposite_blockSum_symm_low, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using h
  · intro i _ k _ h
    exact Fin.ext (congrArg (fun i : Fin (m + n) => i.val) h)
  · intro i hi
    have hι : i.val < j.val := (Finset.mem_filter.mp hi).2.1
    let k : Fin n := ⟨i.val, hι.trans j.isLt⟩
    have hk : Fin.castLE (Nat.le_add_left n m) k = i := rfl
    refine ⟨k, ?_, hk⟩
    rw [← hk] at hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE,
      opposite_blockSum_symm_low, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hi

/-- For a high value, none of the low values lie to its left in the opposite.
Its insertion position is its original position within the first block. -/
theorem insertPos_opposite_blockSum_high {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (j : Fin m) :
    insertPos (Fin.revPerm * blockSumPerm u U) (Fin.addNat j n) =
      insertPos (Fin.revPerm * u) j := by
  classical
  unfold insertPos
  symm
  refine Finset.card_bij (fun i _ => Fin.addNat i n) ?_ ?_ ?_
  · intro i h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_addNat,
      opposite_blockSum_symm_high, Fin.lt_def, Fin.val_castAdd, Nat.add_lt_add_iff_right] using h
  · intro i _ k _ h
    have hv := congrArg Fin.val h
    change i.val + n = k.val + n at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  · intro i hi
    obtain ⟨hi₀, hi₁⟩ := (Finset.mem_filter.mp hi).2
    have hLo : n ≤ i.val := by
      by_contra! h
      let k : Fin n := ⟨i.val, h⟩
      have he : Fin.castLE (Nat.le_add_left n m) k = i := rfl
      rw [← he, opposite_blockSum_symm_low, opposite_blockSum_symm_high] at hi₁
      have hn := (((Fin.revPerm : Equiv.Perm (Fin m)) * u).symm j).isLt
      change m + (((Fin.revPerm : Equiv.Perm (Fin n)) * U).symm k).val <
        (((Fin.revPerm : Equiv.Perm (Fin m)) * u).symm j).val at hi₁
      omega
    let k : Fin m := ⟨i.val - n, by change i.val < j.val + n at hi₀; omega⟩
    have he : Fin.addNat k n = i := Fin.ext (Nat.sub_add_cancel hLo)
    refine ⟨k, ?_, he⟩
    rw [← he] at hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_addNat,
      opposite_blockSum_symm_high, Fin.lt_def, Fin.val_castAdd, Nat.add_lt_add_iff_right] using hi

private theorem descBlock_castLE {m N : ℕ} (h : m ≤ N) (j : Fin m) (s : ℕ)
    (hs : s ≤ j.val) :
    descBlock (Fin.castLE h j) s hs =
      (descBlock j s hs).map (Fin.castLE (Nat.sub_le_sub_right h 1)) := by
  rw [descBlock, descBlock, List.map_ofFn]
  rfl

private theorem descBlock_add {N : ℕ} (j : Fin N) (a b : ℕ) (h : a + b ≤ j.val) :
    descBlock j (a + b) h =
      descBlock j a (by omega) ++
        descBlock (⟨j.val - a, by omega⟩ : Fin N) b (by change b ≤ j.val - a; omega) := by
  simp only [descBlock, List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext t
  apply Fin.ext
  change j.val - 1 - (a + t.val) = j.val - a - 1 - t.val
  omega

/-- Inserting a low value uses precisely its original letters in the second block. -/
theorem insertionBlock_opposite_blockSum_low {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (j : Fin n) :
    insertionBlock (Fin.revPerm * blockSumPerm u U) (Fin.castLE (Nat.le_add_left n m) j) =
      (insertionBlock (Fin.revPerm * U) j).map
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_left n m) 1)) := by
  unfold insertionBlock
  have h (j' : Fin (m + n)) (c c' : ℕ) (hc : c ≤ j'.val) (hc' : c' ≤ j'.val)
      (he : c = c') : descBlock j' c hc = descBlock j' c' hc' := by
    subst c'
    rfl
  rw [h _ _ (j.val - insertPos (Fin.revPerm * U) j) _ (Nat.sub_le _ _) (by
    rw [insertPos_opposite_blockSum_low]; rfl)]
  exact descBlock_castLE (Nat.le_add_left n m) j _ (Nat.sub_le _ _)

/-- Inserting a high value first traverses the low block, then uses its original
insertion block on the high values already inserted. -/
theorem insertionBlock_opposite_blockSum_high {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (j : Fin m) :
    insertionBlock (Fin.revPerm * blockSumPerm u U) (Fin.addNat j n) =
      descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val) ++
        (insertionBlock (Fin.revPerm * u) j).map
          (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right m n) 1)) := by
  unfold insertionBlock
  let c := insertPos (Fin.revPerm * u) j
  have hc : c ≤ j.val := insertPos_le (Fin.revPerm * u) j
  have hLen : (Fin.addNat j n).val - insertPos (Fin.revPerm * blockSumPerm u U) (Fin.addNat j n) =
      n + (j.val - c) := by
    rw [insertPos_opposite_blockSum_high]
    change j.val + n - c = n + (j.val - c)
    omega
  have h (j' : Fin (m + n)) (c c' : ℕ) (hc : c ≤ j'.val) (hc' : c' ≤ j'.val)
      (he : c = c') : descBlock j' c hc = descBlock j' c' hc' := by
    subst c'
    rfl
  rw [h _ _ _ _ (by change n + (j.val - c) ≤ j.val + n; omega) hLen, descBlock_add]
  apply congrArg (descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val) ++ ·)
  simp only [descBlock, List.map_ofFn]
  apply congrArg List.ofFn
  funext t
  apply Fin.ext
  change (j.val + n - n) - 1 - t.val = j.val - 1 - t.val
  omega

end Counting
