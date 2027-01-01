module

public import SchubertCounting.Paper.CountingDetOrderBlocks
public import SchubertCounting.Paper.CountingLetterRankOrder

/-! # Orders of the square and its scalar border at full evaluation tuples -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Schur

variable {D m n : Type*} [DivisionRing D] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The order of a block diagonal sum with a full first block is the sum of the orders,
including when the second block is singular. -/
theorem detOrder_blockDiag {A : Matrix m m (Laur D)} {d : ℤ} (hA : IsOrdDet A d)
    (B : Matrix n n (Laur D)) :
    detOrder (fromBlocks A 0 0 B) = (d : WithTop ℤ) + detOrder B := by
  by_cases hB : IsUnit B
  · obtain ⟨b, hb⟩ := exists_isOrdDet hB
    rw [detOrder_eq_finite (CostChange.IsOrdDet.fromBlocks_diag hA hb),
      detOrder_eq_finite hb, WithTop.coe_add]
  · rw [detOrder_eq_top_iff.mpr hB, add_top, detOrder_eq_top_iff]
    exact fun h => hB (isUnit_blockDiag_right h)

/-- Eliminating the defining square identifies the determinant order of the border.
The identity also holds for a singular Schur complement. -/
theorem detOrder_schur (A : (Matrix m m (Laur D))ˣ) {d : ℤ} (hA : IsOrdDet A.val d)
    (B : Matrix m n (Laur D)) (U : Matrix n m (Laur D)) (Z : Matrix n n (Laur D)) :
    detOrder (fromBlocks A.val B U Z) = (d : WithTop ℤ) + detOrder (Z - U * (A⁻¹).val * B) := by
  let Ai := (A⁻¹).val
  have h₁ : A.val * Ai = 1 := A.mul_inv
  have h₂ : Ai * A.val = 1 := A.inv_mul
  have he : fromBlocks A.val B U Z =
      fromBlocks 1 0 (U * Ai) 1 * fromBlocks A.val 0 0 (Z - U * Ai * B) *
        fromBlocks 1 (Ai * B) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [← Matrix.mul_assoc A.val Ai B, h₁, Matrix.one_mul, Matrix.mul_assoc U Ai A.val,
      h₂, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_assoc U Ai B]
    abel
  rw [he, detOrder_mul_right_zero (CostChange.isOrdDet_upper (Ai * B)),
    detOrder_mul_left_zero (CostChange.isOrdDet_lower (U * Ai)), detOrder_blockDiag hA]

omit [Fintype m] [DecidableEq m] in
/-- Negating a square preserves determinant order. -/
theorem detOrder_neg (Z : Matrix n n (Laur D)) : detOrder (-Z) = detOrder Z := by
  have hN : IsIntUnit (-1 : Matrix n n (Laur D)) := by
    have hint : IsIntMat (-1 : Matrix n n (Laur D)) :=
      fun i j => isIntL_neg (isIntMat_one i j)
    exact ⟨hint, -1, hint, by simp, by simp⟩
  have he : (-1 : Matrix n n (Laur D)) * Z = -Z := neg_one_mul Z
  rw [← he, detOrder_mul_left_zero hN.isOrdDet]

/-- The zero-corner border measures the determinant order of the inverse output
in addition to the order of its defining square. -/
theorem detOrder_inverse_border (A : (Matrix m m (Laur D))ˣ) {d : ℤ} (hA : IsOrdDet A.val d)
    (U : Matrix n m (Laur D)) (V : Matrix m n (Laur D)) :
    detOrder (fromBlocks A.val V U 0) = (d : WithTop ℤ) + detOrder (U * (A⁻¹).val * V) := by
  rw [detOrder_schur A hA, zero_sub, detOrder_neg]

end Schur

section Fullness

variable {E S ι : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h : ℕ}

/-- A tuple preserves fullness for every coefficient family up to the given state size. -/
def PreservesFullness (φ : E →+* S) (Y : Option ι → Matrix (Fin h) (Fin h) S) (bound : ℕ) : Prop :=
  ∀ {s : ℕ}, s ≤ bound → ∀ C : Option ι → Matrix (Fin s) (Fin s) E,
    IsUnit (evalDivisionPencil MNSeries.C C magnusLetter) →
      IsUnit (divisionPencilTensor φ C Y)

/-- Uniform fullness transfers the intrinsic determinant order to a fixed tuple
with the expected copy factor. -/
theorem letterTensorOrder_of_preservesFullness (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) {s bound : ℕ}
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hs : s ≤ bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) {d : ℤ}
    (hd : IsOrdDet (letterPencilLaur C) d) :
    IsOrdDet (letterTensorLaur φ C Y) (h * d) := by
  obtain ⟨P, Q, hP, hQ, hInt, hRed⟩ := letterPencilLaur_normalize C hd.isUnit
  exact letterTensorOrder_eq φ C hd Y hY hP hQ hInt hRed
    (hFull hs (fun j => redMat (P * C j * Q)) hRed)

end Fullness

end Counting.FixedJoin
