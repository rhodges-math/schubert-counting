module

public import SchubertCounting.Paper.CountingFullDifferentialAdvancingCorners
public import SchubertCounting.Paper.CountingFullDifferentialCornerJacobian

/-! # The target logarithmic tensor in the paper's corner-pivot coordinates -/

@[expose] public section

namespace Counting

open Matrix FullDifferential

variable {n : ℕ}

local notation "revWord" => insertionWord (Fin.revPerm : Equiv.Perm (Fin n))
local notation "revPrefix" => insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n))

private theorem reversalPrefix_length_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (revPrefix a).length ≤ (revPrefix b).length := by
  obtain ⟨t, h⟩ := insertionWordUpTo_append (Fin.revPerm : Equiv.Perm (Fin n)) hab hb
  rw [h, List.length_append]
  exact Nat.le_add_right _ _

/-- The strict lower position indexing a reversal step, with columns descending
within each row. -/
def strictLowerReversalIndex (e : {e : LowerPos n // e.col < e.row}) : Fin (revWord).length :=
  let t : Fin e.val.row.val := ⟨e.val.row.val - 1 - e.val.col.val, by
    have h : e.val.col.val < e.val.row.val := e.property; omega⟩
  ⟨(revPrefix e.val.row.val).length + t.val, (reversalStage_letter e.val.row t).choose⟩

private theorem strictLowerReversalIndex_bounds (e : {e : LowerPos n // e.col < e.row}) :
    (revPrefix e.val.row.val).length ≤ (strictLowerReversalIndex e).val ∧
      (strictLowerReversalIndex e).val < (revPrefix (e.val.row.val + 1)).length := by
  rw [insertionWordUpTo_succ _ _ e.val.row.isLt, insertionBlock_rev, List.length_append,
      length_descBlock]
  change _ ≤ (revPrefix e.val.row.val).length + (e.val.row.val - 1 - e.val.col.val) ∧
    (revPrefix e.val.row.val).length + (e.val.row.val - 1 - e.val.col.val) <
      (revPrefix e.val.row.val).length + e.val.row.val
  have he : e.val.col.val < e.val.row.val := e.property
  omega

/-- The reversal visits every strict lower position exactly once. -/
noncomputable def strictLowerReversalEquiv (n : ℕ) :
    {e : LowerPos n // e.col < e.row} ≃ Fin
      (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length :=
  Equiv.ofBijective strictLowerReversalIndex (by
    constructor
    · intro e f h
      have hv := congrArg Fin.val h
      have hr : e.val.row = f.val.row := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hf | he
        · have hc := reversalPrefix_length_mono (Nat.succ_le_of_lt hf) f.val.row.isLt.le
          have hlo := (strictLowerReversalIndex_bounds f).1
          have hhi := (strictLowerReversalIndex_bounds e).2.trans_le hc
          rw [hv] at hhi
          exact (not_lt_of_ge hlo) hhi
        · have hc := reversalPrefix_length_mono (Nat.succ_le_of_lt he) e.val.row.isLt.le
          have hlo := (strictLowerReversalIndex_bounds e).1
          have hhi := (strictLowerReversalIndex_bounds f).2.trans_le hc
          rw [← hv] at hhi
          exact (not_lt_of_ge hlo) hhi
      apply Subtype.ext
      apply LowerPos.ext hr
      apply Fin.ext
      change (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n)) e.val.row.val).length +
          (e.val.row.val - 1 - e.val.col.val) =
        (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n)) f.val.row.val).length +
            (f.val.row.val - 1 - f.val.col.val) at hv
      rw [hr] at hv
      have he := e.property
      have hf := f.property
      change e.val.col.val < e.val.row.val at he
      change f.val.col.val < f.val.row.val at hf
      rw [hr] at he
      omega
    · intro i
      obtain ⟨j, t, ht⟩ := exists_reversalStage_of_index i
      have hj := j.isLt
      have hlt := t.isLt
      let c : Fin n := ⟨j.val - 1 - t.val, by omega⟩
      have hc : c < j := by change j.val - 1 - t.val < j.val; omega
      refine ⟨⟨LowerPos.mk j c hc.le, hc⟩, ?_⟩
      apply Fin.ext
      change (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n)) j.val).length +
          (j.val - 1 - c.val) = i.val
      have hcv : c.val = j.val - 1 - t.val := rfl
      omega)

/-- The lower positions are the diagonal positions, indexed by their rows, together with
the strictly lower positions. -/
def diagonalStrictLowerEquiv (n : ℕ) :
    (Fin n ⊕ {e : LowerPos n // e.col < e.row}) ≃ LowerPos n where
  toFun := Sum.elim insertionDiagPos Subtype.val
  invFun := fun e => if h : e.col < e.row then Sum.inr ⟨e, h⟩ else Sum.inl e.row
  left_inv := by
    intro i
    cases i with
    | inl i => simp [insertionDiagPos]
    | inr e => exact dite_eq_left e.property
  right_inv := by
    intro e
    change Sum.elim insertionDiagPos Subtype.val
      (if h : e.col < e.row then Sum.inr ⟨e, h⟩ else Sum.inl e.row) = e
    split_ifs with h
    · rfl
    · exact LowerPos.ext rfl (le_antisymm (not_lt.mp h) e.col_le_row)

/-- The pairing order places the original diagonal before the complete reversing
word. It enumerates the same positions as the row-major order. -/
noncomputable def targetReversalEquiv (n : ℕ) :
    Fin (n + (insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).length) ≃ LowerPos n :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (strictLowerReversalEquiv n).symm).trans
        (diagonalStrictLowerEquiv n))

private theorem targetReversalEquiv_diag (i : Fin n) :
    targetReversalEquiv n (Fin.castAdd (revWord).length i) = insertionDiagPos i := by
  have h : Fin.castAdd (revWord).length i =
      finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin (revWord).length) := rfl
  rw [h]
  simp [targetReversalEquiv, diagonalStrictLowerEquiv]

private theorem targetReversalEquiv_strict (i : Fin (revWord).length) :
    targetReversalEquiv n (Fin.natAdd n i) = ((strictLowerReversalEquiv n).symm i).val := by
  have h : Fin.natAdd n i =
      finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin (revWord).length) := rfl
  rw [h]
  simp [targetReversalEquiv, diagonalStrictLowerEquiv]

variable {k K Γ V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module K V] [Module k V]

/-- The diagonal corner pivot of a lower Monge matrix is its diagonal entry. -/
theorem cornerPivot_diag (ν : AddValuation K (WithTop Γ))
    {g : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget ν g) (j : Fin n) :
    cornerPivot g (insertionDiagPos j) = g j j := by
  let e := insertionDiagPos j
  have hr (i : Fin (e.col.val + 1)) : cornerPivotRow e i = cornerPivotCol e i := by
    apply Fin.ext
    simp only [cornerPivotRow, cornerPivotCol, e, insertionDiagPos,
      LowerPos.row_mk, LowerPos.col_mk, Nat.sub_self, zero_add]
  have hL : (cornerPivotSquare g e).IsLowerTriangular := by
    intro i l hil
    change g (cornerPivotRow e i) (cornerPivotCol e l) = 0
    rw [hr]
    exact hT.zero _ _ hil
  have hP : (cornerPivotPrefix g e).IsLowerTriangular := by
    intro i l hil
    change g (cornerPivotRow e i.castSucc) (cornerPivotCol e l.castSucc) = 0
    rw [hr]
    exact hT.zero _ _ hil
  have hDet : (cornerPivotSquare g e).det = (cornerPivotPrefix g e).det * g j j := by
    rw [Matrix.det_of_isLowerTriangular _ hL, Matrix.det_of_isLowerTriangular _ hP,
        Fin.prod_univ_castSucc]
    change (∏ i, cornerPivotPrefix g e i i) *
      g (cornerPivotRow e (Fin.last _)) (cornerPivotCol e (Fin.last _)) =
      (∏ i, cornerPivotPrefix g e i i) * g j j
    rw [cornerPivotRow_last, cornerPivotCol_last]
    rfl
  change (cornerPivotSquare g e).det / (cornerPivotPrefix g e).det = _
  rw [hDet, mul_comm, mul_div_cancel_right₀ _ (cornerPivot_value ν hT e).2.1]

variable {m : ℕ}

private theorem target_logPivots_corner_order (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)
    (ν : AddValuation K (WithTop Γ)) (hT : IsMongeTarget ν A.val) :
    Fin.append (matrixDiagonalLogPivots D A) (targetAdvancingLogPivot D A) =
      fun i => logDerivative D (cornerPivot A.val (targetReversalEquiv (m + 1) i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, targetReversalEquiv_diag, cornerPivot_diag ν hT]
    rfl
  · rw [Fin.append_right, targetReversalEquiv_strict]
    let e := (strictLowerReversalEquiv (m + 1)).symm j
    let t : Fin e.val.row.val := ⟨e.val.row.val - 1 - e.val.col.val, by
      have h : e.val.col.val < e.val.row.val := e.property
      omega⟩
    have hi : j.val =
        (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin (m + 1))) e.val.row.val).length + t.val :=
      congrArg Fin.val ((strictLowerReversalEquiv (m + 1)).apply_symm_apply j).symm
    have h := targetAdvancingLogPivot_eq_corner_at D A ν hT e.val.row t j hi
    let c : Fin (m + 1) := ⟨e.val.row.val - 1 - t.val, by have := e.val.row.isLt; omega⟩
    let e' := LowerPos.mk e.val.row c (by change e.val.row.val - 1 - t.val ≤ e.val.row.val; omega)
    have he : e' = e.val := by
      apply LowerPos.ext
      · rfl
      · apply Fin.ext
        change e.val.row.val - 1 - (e.val.row.val - 1 - e.val.col.val) = e.val.col.val
        have hl : e.val.col.val < e.val.row.val := e.property
        omega
    change targetAdvancingLogPivot D A j = logDerivative D (cornerPivot A.val e') at h
    exact he ▸ h

end Counting
