module

public import SchubertCounting.Paper.CountingConsistencyTestLabel

/-!
# Rank one

In rank one the only label is consistent. For `n = 1` there is one position, the matrix `M`
is `(1)`, and every label with `j(e) ≤ e`, `j(j(e)) = j(e)` and no parameters is consistent
(`ofData_mem_rankOne`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

/-- In rank one the insertion words are empty. -/
theorem word_eq_nil (word : List (Fin (1 - 1))) : word = [] := by
  cases word with
  | nil => rfl
  | cons i _ => exact absurd i.2 (by simp)

/-- In rank one the product of shears is the identity. -/
theorem shearList_one {Q : Type*} [Ring Q] (τ : Equiv.Perm (Fin 1)) (word : List (Fin (1 - 1)))
    (c : List Bool) (q : ℕ → Q) : shearList τ word c q = 1 := by
  rw [word_eq_nil word]; cases c <;> rfl

/-- In rank one the inverse product of shears is the identity. -/
theorem shearListInv_one {Q : Type*} [Ring Q] (τ : Equiv.Perm (Fin 1))
    (word : List (Fin (1 - 1))) (c : List Bool) (q : ℕ → Q) : shearListInv τ word c q = 1 := by
  rw [word_eq_nil word]; cases c <;> rfl

/-- There is one position in rank one. -/
instance : Subsingleton (LowerPos 1) :=
  inferInstanceAs (Subsingleton {e : Fin 1 × Fin 1 // e.2 ≤ e.1})

variable (a a' z : Equiv.Perm (Fin 1))

/-- In rank one the matrix `M(q)` is `(1)`. -/
theorem formalMatrix_one (e : LowerPos 1) (f : AllowedPos z) : formalMatrix a a' z e f = 1 := by
  simp only [formalMatrix, paramMatrix, spaceMap, shearX, shearXInv, shearList_one,
    shearListInv_one]
  rw [Subsingleton.elim e.row f.1.row, Subsingleton.elim f.1.col e.col, Matrix.one_apply_eq,
    Matrix.one_apply_eq, one_mul]

/-- In rank one there is one allowed position. -/
theorem card_allowedPos_one : Fintype.card (AllowedPos z) = 1 := by
  rw [Counting.card_allowedPos, Subsingleton.elim z 1, CoxeterSystem.length_one]

variable {a a' z} {L : Label 1 (numParams a a' z)}

/-- In rank one the anchor determinant is `1`. -/
theorem anchorDet_one : anchorDet a a' z L = 1 := by
  obtain ⟨f⟩ : Nonempty (AllowedPos z) :=
    Fintype.card_pos_iff.1 (by rw [card_allowedPos_one]; norm_num)
  rw [anchorDet, Matrix.det_eq_elem_of_card_eq_one (card_allowedPos_one z) f, anchorMat,
    Matrix.submatrix_apply, formalMatrix_one]

/-- In rank one the Cramer numerators are `1`. -/
theorem cramerNum_one (e : LowerPos 1) (f : AllowedPos z) : cramerNum a a' z L e f = 1 := by
  have : Subsingleton (AllowedPos z) :=
    Fintype.card_le_one_iff_subsingleton.1 (card_allowedPos_one z).le
  rw [cramerNum, Matrix.adjugate_subsingleton, Matrix.mul_one, formalMatrix_one]

/-- **In rank one every label is consistent.** -/
theorem isConsistent_one (hL : L.IsLabel z) : IsConsistent a a' z stdWeight L := by
  refine ⟨by rw [anchorDet_one]; exact one_ne_zero, fun e f => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · have h1 : cramerNum a a' z L e f ≠ 0 := by rw [cramerNum_one]; exact one_ne_zero
    simp only [hatVal, h1, ↓reduceIte]
    rw [monoVal_eq hL, Subsingleton.elim (anchorRows z L f) e, cramerNum_one, anchorDet_one,
      sub_self, zero_add, sub_self, toLex_zero, WithTop.coe_zero]
  · exact absurd (Subsingleton.elim _ _) h

/-- In rank one, `ofData j 𝓔` is a label when there are no parameters. -/
theorem isLabel_one {j : LowerPos 1 → LowerPos 1} (hj1 : ∀ e, j e ≤ e)
    (hj2 : ∀ e, j (j e) = j e) (E : Matrix (Fin (numParams a a' z)) (Fin (numParams a a' z)) ℤ)
    (hd : numParams a a' z = 0) : (Label.ofData j E).IsLabel z := by
  have hj : ∀ e, j e = e := fun e => Subsingleton.elim _ _
  have hN : Fintype.card (Label.ofAnchor (d := numParams a a' z) j).NonAnchor =
      numParams a a' z := by
    rw [hd, Fintype.card_eq_zero_iff]; exact ⟨fun e => e.2 (hj e.1)⟩
  have hA : Fintype.card (Label.ofData j E).Anchor = 1 := by
    rw [Fintype.card_eq_one_iff]
    obtain ⟨e⟩ : Nonempty (LowerPos 1) := ⟨⟨(0, 0), le_rfl⟩⟩
    exact ⟨⟨e, hj e⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
  have : IsEmpty (Fin (numParams a a' z)) := by rw [hd]; infer_instance
  refine ⟨hj1, hj2, by rw [hA, card_allowedPos_one], (card_nonAnchor_eq _).trans hN,
    fun e he => ofData_row_anchor E he, fun e i => isEmptyElim i, ?_⟩
  rw [Matrix.det_isEmpty]; exact one_ne_zero

end Counting
