module

public import SchubertCounting.Paper.CountingFullDifferentialPivotCoordinates

/-! # The right-to-left schedule of the pivot tensor -/

@[expose] public section

namespace Counting

variable {n : ℕ}

/-- The longest insertion word in the order in which the paper exchanges rows. -/
def pivotReversalWord (n : ℕ) : List (Fin (n - 1)) :=
  (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).reverse

/-- The original row labels after a prefix of the right-to-left reversal. -/
def pivotReversalOrder (n s : ℕ) : Equiv.Perm (Fin n) :=
  wordPerm ((pivotReversalWord n).take s)

/-- The original labels of the left and right rows at a step of the reversal. -/
def pivotReversalRows (i : Fin (pivotReversalWord n).length) : Fin n × Fin n :=
  let ρ := pivotReversalOrder n i.val
  let k := (pivotReversalWord n)[i.val]
  (ρ (letterLeft k), ρ (letterRight k))

/-- Before the first exchange the reversal order is the identity. -/
@[simp] theorem pivotReversalOrder_zero (n : ℕ) : pivotReversalOrder n 0 = 1 := rfl

/-- One more step of the reversal multiplies the order by the next adjacent transposition. -/
theorem pivotReversalOrder_succ (i : Fin (pivotReversalWord n).length) :
    pivotReversalOrder n (i.val + 1) =
      pivotReversalOrder n i.val * adjSwap (pivotReversalWord n)[i.val] := by
  unfold pivotReversalOrder
  rw [List.take_succ_eq_append_getElem i.isLt, wordPerm_append, wordPerm_singleton]

private theorem wordPerm_reverse_for_reversal (s : List (Fin (n - 1))) :
    wordPerm (n := n) s.reverse = (wordPerm s)⁻¹ := by
  induction s with
  | nil => simp [wordPerm]
  | cons i s ih =>
    rw [List.reverse_cons, wordPerm_append, wordPerm_singleton, ih]
    change (wordPerm s)⁻¹ * adjSwap i = (adjSwap i * wordPerm s)⁻¹
    rw [_root_.mul_inv_rev, adjSwap, Equiv.swap_inv]

private theorem pivotReversalOrder_eq_forward (n s : ℕ) :
    pivotReversalOrder n s =
      (Fin.revPerm : Equiv.Perm (Fin n)) *
        wordPerm (n := n) ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).take
          ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length - s)) := by
  let u := wordPerm (n := n) ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).take
    ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length - s))
  let v := wordPerm (n := n) ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).drop
    ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length - s))
  have h : u * v = Fin.revPerm := by
    dsimp only [u, v]
    rw [← wordPerm_append, List.take_append_drop, wordPerm_insertionWord]
  have hv : pivotReversalOrder n s = v⁻¹ := by
    rw [pivotReversalOrder, pivotReversalWord, List.take_reverse, wordPerm_reverse_for_reversal]
  change _ = Fin.revPerm * u
  calc
    pivotReversalOrder n s = v⁻¹ := hv
    _ = (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ * u := by
      rw [← h, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    _ = Fin.revPerm * u := rfl

private theorem forward_rows_of_strictLower (e : {e : LowerPos n // e.col < e.row}) :
    let i := strictLowerReversalEquiv n e
    let ρ := wordPerm ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).take i.val)
    let k := (insertionWord (Fin.revPerm : Equiv.Perm (Fin n)))[i.val]
    (ρ (letterLeft k)).val = e.val.row.val - 1 - e.val.col.val ∧
      ρ (letterRight k) = e.val.row := by
  intro i ρ k
  let j := e.val.row
  let t : Fin j.val := ⟨j.val - 1 - e.val.col.val, by
    have h := e.property
    change e.val.col.val < j.val at h
    omega⟩
  have hI : i.val =
      (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n)) j.val).length + t.val := rfl
  have hLetter : k.val = j.val - 1 - t.val := by
    obtain ⟨_, hk⟩ := reversalStage_letter j t
    exact hk
  have hLeft : (letterLeft (n := n) k).val = j.val - 1 - t.val := hLetter
  have hRight : (letterRight (n := n) k).val = j.val - t.val := by
    change k.val + 1 = j.val - t.val
    have ht := t.isLt
    omega
  have hBefore (x : Fin n) (hx : x.val ≤ j.val - t.val) :
      (ρ x).val = if x.val = j.val - t.val then j.val else j.val - 1 - x.val := by
    change (wordPerm ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).take i.val) x).val = _
    rw [hI]
    exact reversalStage_perm_apply j t.val t.isLt.le x hx
  have ht := t.isLt
  constructor
  · rw [hBefore _ (by omega), hLeft, ite_eq_right (by omega)]
    change j.val - 1 - (j.val - 1 - t.val) = t.val
    omega
  · apply Fin.ext
    rw [hBefore _ (by omega), hRight, ite_eq_left rfl]

/-- The positions of the pivot reversal word correspond, in reverse order, to the
positions of the insertion word of the longest permutation. -/
def forwardIndex (n : ℕ) :
    Fin (pivotReversalWord n).length ≃
      Fin (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length :=
  (finCongr (show (pivotReversalWord n).length =
      (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length from
    List.length_reverse)).trans Fin.revPerm

private theorem reverse_rows_of_forwardIndex (i : Fin (pivotReversalWord n).length) :
    let j := forwardIndex n i
    let ρ := wordPerm ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).take j.val)
    let k := (insertionWord (Fin.revPerm : Equiv.Perm (Fin n)))[j.val]
    pivotReversalRows i = ((ρ (letterRight k)).rev, (ρ (letterLeft k)).rev) := by
  intro j ρ k
  have hJ : j.val = (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length - 1 - i.val := by
    simp [j, forwardIndex, Fin.val_rev]
    omega
  have hi : i.val < (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length := by
    simpa only [pivotReversalWord, List.length_reverse] using i.isLt
  have hJ' : (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length - i.val = j.val + 1 := by
    omega
  have he : (pivotReversalWord n)[i.val] = k := by
    change (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).reverse[i.val] =
      (insertionWord (Fin.revPerm : Equiv.Perm (Fin n)))[j.val]
    rw [List.getElem_reverse]
    exact getElem_congr_idx hJ.symm
  have hρ : pivotReversalOrder n i.val = Fin.revPerm * (ρ * adjSwap k) := by
    rw [pivotReversalOrder_eq_forward, hJ', List.take_succ_eq_append_getElem j.isLt,
      wordPerm_append, wordPerm_singleton]
  unfold pivotReversalRows
  rw [he, hρ]
  change ((ρ (adjSwap k (letterLeft k))).rev, (ρ (adjSwap k (letterRight k))).rev) = _
  rw [show adjSwap k (letterLeft k) = letterRight k from Equiv.swap_apply_left _ _,
    show adjSwap k (letterRight k) = letterLeft k from Equiv.swap_apply_right _ _]

/-- A strictly lower position in row `j` and column `c` gives the reflected pair of rows
`(rev j, rev (j - 1 - c))`; this is a bijection onto the increasing pairs. -/
def reflectedRowPair (n : ℕ) :
    {e : LowerPos n // e.col < e.row} ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun e :=
    let j := e.val.row
    let t : Fin n := ⟨j.val - 1 - e.val.col.val, by
      have h := j.isLt
      omega⟩
    ⟨(j.rev, t.rev), Fin.rev_lt_rev.mpr (by
      have h := e.property
      change e.val.col.val < j.val at h
      change j.val - 1 - e.val.col.val < j.val
      omega)⟩
  invFun p :=
    let j := p.val.1.rev
    let t := p.val.2.rev
    let ht := Fin.rev_lt_rev.mpr p.property
    let c : Fin n := ⟨j.val - 1 - t.val, by have h := j.isLt; omega⟩
    let hct : c < j := by
      change t.val < j.val at ht
      change j.val - 1 - t.val < j.val
      omega
    ⟨LowerPos.mk j c hct.le, hct⟩
  left_inv e := by
    apply Subtype.ext
    apply LowerPos.ext
    · exact Fin.rev_rev _
    · apply Fin.ext
      change e.val.row.rev.rev.val - 1 -
        (Fin.rev (Fin.rev (⟨e.val.row.val - 1 - e.val.col.val, _⟩ : Fin n))).val = e.val.col.val
      rw [Fin.rev_rev, Fin.rev_rev]
      change e.val.row.val - 1 - (e.val.row.val - 1 - e.val.col.val) = e.val.col.val
      have h := e.property
      change e.val.col.val < e.val.row.val at h
      omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.rev_rev _
    · have h := Fin.rev_lt_rev.mpr p.property
      change p.val.2.rev.val < p.val.1.rev.val at h
      have hb : p.val.1.rev.val - 1 - (p.val.1.rev.val - 1 - p.val.2.rev.val) < n := by
        have hp := p.val.1.rev.isLt
        omega
      let t : Fin n := ⟨_, hb⟩
      change t.rev = p.val.2
      have ht : t = p.val.2.rev := Fin.ext (by
        change p.val.1.rev.val - 1 - (p.val.1.rev.val - 1 - p.val.2.rev.val) = _
        omega)
      rw [ht, Fin.rev_rev]

/-- Each ordered pair of original row labels is exchanged at exactly one step
of the paper's right-to-left reversal. -/
noncomputable def pivotReversalPairEquiv (n : ℕ) :
    Fin (pivotReversalWord n).length ≃ {p : Fin n × Fin n // p.1 < p.2} :=
  (forwardIndex n).trans ((strictLowerReversalEquiv n).symm.trans (reflectedRowPair n))

/-- The pair attached to a step of the reversal is the pair of rows exchanged at that step. -/
theorem pivotReversalPairEquiv_rows (i : Fin (pivotReversalWord n).length) :
    (pivotReversalPairEquiv n i).val = pivotReversalRows i := by
  let j := forwardIndex n i
  let e := (strictLowerReversalEquiv n).symm j
  let s := insertionWord (Fin.revPerm : Equiv.Perm (Fin n))
  let P (k : Fin s.length) : Prop :=
    let ρ := wordPerm (n := n) (s.take k.val)
    (ρ (letterLeft s[k.val])).val = e.val.row.val - 1 - e.val.col.val ∧
      ρ (letterRight s[k.val]) = e.val.row
  have hP : P (strictLowerReversalEquiv n e) := forward_rows_of_strictLower e
  have hj : strictLowerReversalEquiv n e = j := (strictLowerReversalEquiv n).apply_symm_apply j
  have hF : P j := hj ▸ hP
  rw [reverse_rows_of_forwardIndex]
  apply Prod.ext
  · exact congrArg Fin.rev hF.2.symm
  · exact congrArg Fin.rev (Fin.ext hF.1.symm)

end Counting
