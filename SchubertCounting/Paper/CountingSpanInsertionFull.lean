module

public import SchubertCounting.Paper.CountingSpanInsertionWords
public import SchubertCounting.Paper.CountingSpanInsertionPositions

/-! # Full insertion of a lower unitriangular Monge matrix -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- At a strict lower position subtract the value in the next column of that row. -/
def insertionRowDifference (ω : LowerPos n → Γ) (e : LowerPos n) : Γ :=
  if h : e.col < e.row then
    let next : Fin n := ⟨e.col.val + 1, (Nat.succ_le_of_lt h).trans_lt e.row.isLt⟩
    ω e - ω (LowerPos.mk e.row next (Nat.succ_le_of_lt h))
  else 0

/-- The leading matrix after stripping still satisfies the strict Monge inequalities. -/
theorem stripLastInsertion_leading_monge (ν : AddValuation K (WithTop Γ))
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLowerUni L)
    (hnz : ∀ i j, j ≤ i → L i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (n + 1) => val0 ν (L e.row e.col))) :
    IsStrictMongeValue (fun e : LowerPos n =>
      val0 ν ((stripLastInsertion L).submatrix Fin.castSucc Fin.castSucc e.row e.col)) := by
  intro i k j l hjl hli hik
  simp only [LowerPos.row_mk, LowerPos.col_mk, submatrix_apply]
  rw [(stripLastInsertion_value ν hL hnz hm (hjl.le.trans hli)).2,
    (stripLastInsertion_value ν hL hnz hm (hli.trans hik.le)).2,
    (stripLastInsertion_value ν hL hnz hm hli).2,
    (stripLastInsertion_value ν hL hnz hm (hjl.le.trans (hli.trans hik.le))).2]
  exact hm i.castSucc k.castSucc j.castSucc l.castSucc hjl hli hik

/-- A leading-square row difference keeps the value it had in the original matrix. -/
theorem insertionRowDifference_strip (ν : AddValuation K (WithTop Γ))
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLowerUni L)
    (hnz : ∀ i j, j ≤ i → L i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (n + 1) => val0 ν (L e.row e.col)))
    (e : LowerPos n) :
    insertionRowDifference
        (fun k : LowerPos n => val0 ν (Matrix.submatrix (stripLastInsertion L)
          Fin.castSucc Fin.castSucc k.row k.col)) e =
      insertionRowDifference (fun k : LowerPos (n + 1) => val0 ν (L k.row k.col))
        (insertionCastPos e) := by
  by_cases h : e.col < e.row
  · have h' : (insertionCastPos e).col < (insertionCastPos e).row := h
    rw [insertionRowDifference, dite_eq_left h, insertionRowDifference, dite_eq_left h']
    let j : Fin n := ⟨e.col.val + 1, (Nat.succ_le_of_lt h).trans_lt e.row.isLt⟩
    change val0 ν (stripLastInsertion L e.row.castSucc e.col.castSucc) -
        val0 ν (stripLastInsertion L e.row.castSucc j.castSucc) =
      val0 ν (L e.row.castSucc e.col.castSucc) - val0 ν (L e.row.castSucc j.castSucc)
    rw [(stripLastInsertion_value ν hL hnz hm e.col_le_row).2,
      (stripLastInsertion_value ν hL hnz hm (show j ≤ e.row from Nat.succ_le_of_lt h)).2]
  · have h' : ¬(insertionCastPos e).col < (insertionCastPos e).row := h
    simp [insertionRowDifference, h, h']

/-- The full insertion word evaluates to the given unitriangular Monge matrix, with nonzero
coefficients whose finite values are exactly the successive row differences. -/
theorem exists_fullInsertion (ν : AddValuation K (WithTop Γ)) {L : Matrix (Fin n) (Fin n) K}
    (hL : IsLowerUni L) (hnz : ∀ i j, j ≤ i → L i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (L e.row e.col))) :
    ∃ q : List K, q.length = (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length ∧
      (∀ x ∈ q, x ≠ 0) ∧
      insertionWordProduct (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))) q = L ∧
      q.map (val0 ν) =
        (fullInsertionPositions n).map
          (insertionRowDifference (fun e : LowerPos n => val0 ν (L e.row e.col))) := by
  induction n with
  | zero =>
    exact ⟨[], rfl, by simp, Matrix.ext fun r => r.elim0, rfl⟩
  | succ n ih =>
    let B := (stripLastInsertion L).submatrix Fin.castSucc Fin.castSucc
    have hB : IsLowerUni B := stripLastInsertion_isLowerUni hL
    have hBz (i j : Fin n) (hij : j ≤ i) : B i j ≠ 0 :=
      (stripLastInsertion_value ν hL hnz hm hij).1
    have hBm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (B e.row e.col)) :=
      stripLastInsertion_leading_monge ν hL hnz hm
    obtain ⟨q, hqLen, hqz, hqProd, hqVal⟩ := ih hB hBz hBm
    let q' := fullInsertionCoeffs (lastRowRatio L) n le_rfl
    let w₁ : List (Fin n) :=
      (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).map (Fin.castLE (Nat.sub_le n 1))
    let w₂ : List (Fin n) := descBlock (Fin.last n) n le_rfl
    have hws : (insertionWord (Fin.revPerm : Equiv.Perm (Fin (n + 1))) : List (Fin n)) =
        w₁ ++ w₂ := insertionWord_rev_succ
    have hW : w₁.length = q.length := by simp [w₁, hqLen]
    have hW' : w₂.length = q'.length := by
      have he : w₂.length = n := length_descBlock (n := n + 1) (Fin.last n) n le_rfl
      rw [he]
      simp [q', fullInsertionCoeffs]
    have hlast (i : Fin (n + 1)) : L (Fin.last n) i ≠ 0 := hnz _ _ (Fin.le_last i)
    have hq'Val : q'.map (val0 ν) =
        (List.ofFn (insertionLastPos (n := n))).map
          (insertionRowDifference (fun e : LowerPos (n + 1) => val0 ν (L e.row e.col))) := by
      simp only [q', fullInsertionCoeffs, List.map_ofFn]
      congr 1
      funext i
      let j := i.rev
      change val0 ν (lastRowRatio L j) =
        insertionRowDifference (fun e : LowerPos (n + 1) => val0 ν (L e.row e.col))
          (insertionLastPos i)
      have hj : (insertionLastPos i).col < (insertionLastPos i).row := Fin.castSucc_lt_last j
      rw [val0_lastRowRatio ν (hlast j.castSucc) (hlast j.succ),
        insertionRowDifference, dite_eq_left hj]
      rfl
    refine ⟨q ++ q', ?_, ?_, ?_, ?_⟩
    · calc
        (q ++ q').length = q.length + q'.length := List.length_append
        _ = w₁.length + w₂.length := by rw [hW, hW']
        _ = (w₁ ++ w₂).length := List.length_append.symm
        _ = _ := congrArg List.length hws.symm
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hqz x h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
        exact mul_ne_zero (inv_ne_zero (hlast i.rev.succ)) (hlast i.rev.castSucc)
    · have hLeft : insertionWordProduct (n := n + 1) w₁ q = insertionExtendLeading B :=
        (insertionWordProduct_cast _ q).trans (congrArg insertionExtendLeading hqProd)
      have hRight : insertionWordProduct (n := n + 1) w₂ q' =
          (fullInsertionBlock (lastRowRatio L) n le_rfl).val := insertionWordProduct_fullBlock _ _ _
      have hStrip : stripLastInsertion L = insertionExtendLeading B :=
        stripLastInsertion_extendLeading hL hlast
      calc
        _ = insertionWordProduct (n := n + 1) (w₁ ++ w₂) (q ++ q') :=
          congrArg (fun w => insertionWordProduct (n := n + 1) w (q ++ q')) hws
        _ = insertionWordProduct (n := n + 1) w₁ q * insertionWordProduct (n := n + 1) w₂ q' :=
          insertionWordProduct_append (n := n + 1) hW w₂ q'
        _ = _ := by rw [hLeft, hRight, ← hStrip, stripLastInsertion_restore]
    · simp only [List.map_append, hqVal, hq'Val, fullInsertionPositions, List.map_append,
        List.map_map]
      congr 1
      exact List.map_congr_left fun e _ => insertionRowDifference_strip ν hL hnz hm e

end Counting
