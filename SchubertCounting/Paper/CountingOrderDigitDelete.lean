module

public import SchubertCounting.Paper.CountingOrderDigitSchur

/-! # Deleting a row and column in the determinant-order chain

Moving the deleted row and column to the last positions leaves the determinant order
unchanged. The inverse entry uses the reversed row and column positions.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {D n m : Type*} [DivisionRing D] [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- Independent permutations of rows and columns preserve a finite determinant order. -/
theorem IsOrdDet.submatrix_independent {X : Matrix n n (Laur D)} {d : ℤ}
    (h : IsOrdDet X d) (er ec : m ≃ n) : IsOrdDet (X.submatrix er ec) d := by
  let σ := er.trans ec.symm
  have he : X.submatrix er ec = X.submatrix er er * permMat σ := by
    ext i j
    rw [mul_permMat]
    simp [σ]
  rw [he]
  simpa only [add_zero] using (h.submatrix er).mul (isIntUnit_permMat σ).isOrdDet

/-- Independent row and column reindexings also preserve infinite determinant order. -/
theorem detOrder_submatrix_independent (X : Matrix n n (Laur D)) (er ec : m ≃ n) :
    detOrder (X.submatrix er ec) = detOrder X := by
  by_cases hX : IsUnit X
  · obtain ⟨d, hd⟩ := exists_isOrdDet hX
    rw [detOrder_eq_finite (hd.submatrix_independent er ec), detOrder_eq_finite hd]
  · have hSub : ¬ IsUnit (X.submatrix er ec) := by
      intro h
      obtain ⟨d, hd⟩ := exists_isOrdDet h
      have hback := hd.submatrix_independent er.symm ec.symm
      have he : (X.submatrix er ec).submatrix er.symm ec.symm = X := by
        ext i j
        simp
      rw [he] at hback
      exact hX hback.isUnit
    rw [detOrder_eq_top_iff.mpr hSub, detOrder_eq_top_iff.mpr hX]

/-- The chain step for any deleted row and column with a full complementary minor. -/
theorem detOrder_delete_entry {X I : Matrix n n (Laur D)} (hI : X * I = 1)
    (er ec : m ⊕ Fin 1 ≃ n) {d : ℤ}
    (hMinor : IsOrdDet (X.submatrix (er ∘ Sum.inl) (ec ∘ Sum.inl)) d) :
    let a := I (ec (.inr 0)) (er (.inr 0))
    a ≠ 0 ∧ detOrder X = ((d - ordZ a : ℤ) : WithTop ℤ) := by
  let Y := X.submatrix er ec
  let I' := I.submatrix ec er
  let M := Y.toBlocks₁₁
  have hM : IsOrdDet M d := hMinor
  have hY : fromBlocks M Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ = Y := fromBlocks_toBlocks Y
  have hYI : fromBlocks M Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ * I' = 1 := by
    rw [hY]
    change X.submatrix er ec * I.submatrix ec er = 1
    rw [Matrix.submatrix_mul_equiv, hI, Matrix.submatrix_one_equiv]
  obtain ⟨u, hu⟩ := hM.isUnit
  let U : Matrix m m (Laur D) := ↑u⁻¹
  have hU₁ : M * U = 1 := by rw [← hu]; exact Units.mul_inv u
  have hU₂ : U * M = 1 := by rw [← hu]; exact Units.inv_mul u
  have hStep := detOrder_schur_entry hM hU₁ hU₂ Y.toBlocks₁₂ Y.toBlocks₂₁
    Y.toBlocks₂₂ I' hYI
  rw [hY, show detOrder Y = detOrder X from detOrder_submatrix_independent X er ec] at hStep
  exact hStep

/-- The determinant-order chain starts at order zero for the empty square. -/
theorem detOrder_empty [IsEmpty n] (X : Matrix n n (Laur D)) : detOrder X = 0 := by
  have h : X = 1 := Matrix.ext fun i _ => isEmptyElim i
  rw [h]
  exact detOrder_eq_zero_of_intUnit isIntUnit_one

end Counting
