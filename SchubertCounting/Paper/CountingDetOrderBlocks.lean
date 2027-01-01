module

public import SchubertCounting.Paper.CountingDetOrder
public import SchubertCounting.Paper.CountingRankDigitBorder

/-!
# Eliminating a block of determinant order zero

An invertible block of order zero can be eliminated without changing the
determinant order of its Schur complement. The equality includes singular
complements.
-/

@[expose] public section

namespace Counting

open Matrix CostChange

variable {D m n : Type*} [DivisionRing D] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- Simultaneous reindexing of rows and columns preserves determinant order. -/
theorem detOrder_submatrix_equiv (A : Matrix n n (Laur D)) (e : m ≃ n) :
    detOrder (A.submatrix e e) = detOrder A := by
  by_cases h : IsUnit A
  · obtain ⟨d, hd⟩ := exists_isOrdDet h
    rw [detOrder_eq_finite (hd.submatrix e), detOrder_eq_finite hd]
  · rw [detOrder_eq_top_iff.mpr h]
    apply detOrder_eq_top_iff.mpr
    intro h'
    obtain ⟨d, hd⟩ := exists_isOrdDet h'
    have he : (A.submatrix e e).submatrix e.symm e.symm = A := by
      ext i j
      simp only [submatrix_apply, Equiv.apply_symm_apply]
    exact h (he ▸ (hd.submatrix e.symm).isUnit)

/-- Left multiplication by a full square of order zero preserves determinant order. -/
theorem detOrder_mul_left_zero {L : Matrix n n (Laur D)} (hL : IsOrdDet L 0)
    (A : Matrix n n (Laur D)) : detOrder (L * A) = detOrder A := by
  by_cases ha : IsUnit A
  · rw [detOrder_mul hL.isUnit ha, detOrder_eq_finite hL, WithTop.coe_zero, zero_add]
  · obtain ⟨u, hu⟩ := hL.isUnit
    have h : ¬ IsUnit (L * A) := by rwa [← hu, Units.isUnit_units_mul]
    rw [detOrder_eq_top_iff.mpr ha, detOrder_eq_top_iff.mpr h]

/-- Right multiplication by a full square of order zero preserves determinant order. -/
theorem detOrder_mul_right_zero {L : Matrix n n (Laur D)} (hL : IsOrdDet L 0)
    (A : Matrix n n (Laur D)) : detOrder (A * L) = detOrder A := by
  by_cases ha : IsUnit A
  · rw [detOrder_mul ha hL.isUnit, detOrder_eq_finite hL, WithTop.coe_zero, add_zero]
  · obtain ⟨u, hu⟩ := hL.isUnit
    have h : ¬ IsUnit (A * L) := by rwa [← hu, Units.isUnit_mul_units]
    rw [detOrder_eq_top_iff.mpr ha, detOrder_eq_top_iff.mpr h]

/-- An invertible block diagonal square has an invertible lower-right block. -/
theorem isUnit_blockDiag_right {A : Matrix m m (Laur D)} {B : Matrix n n (Laur D)}
    (h : IsUnit (fromBlocks A 0 0 B)) : IsUnit B := by
  obtain ⟨u, hu⟩ := h
  let V : Matrix (m ⊕ n) (m ⊕ n) (Laur D) := ↑u⁻¹
  have h₁ : fromBlocks A 0 0 B * V = 1 := hu ▸ u.mul_inv
  have h₂ : V * fromBlocks A 0 0 B = 1 := hu ▸ u.inv_mul
  rw [← fromBlocks_toBlocks V, fromBlocks_multiply, ← fromBlocks_one] at h₁ h₂
  refine ⟨⟨B, V.toBlocks₂₂, ?_, ?_⟩, rfl⟩
  · simpa only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add] using congrArg toBlocks₂₂ h₁
  · simpa only [toBlocks_fromBlocks₂₂, Matrix.mul_zero, zero_add] using congrArg toBlocks₂₂ h₂

/-- A block diagonal matrix with a block of order zero has the order of
its other block. -/
theorem detOrder_blockDiag_zero {A : Matrix m m (Laur D)} (hA : IsOrdDet A 0)
    (B : Matrix n n (Laur D)) : detOrder (fromBlocks A 0 0 B) = detOrder B := by
  by_cases hB : IsUnit B
  · obtain ⟨d, hd⟩ := exists_isOrdDet hB
    rw [detOrder_eq_finite (CostChange.IsOrdDet.fromBlocks_diag hA hd), detOrder_eq_finite hd,
        zero_add]
  · rw [detOrder_eq_top_iff.mpr hB, detOrder_eq_top_iff.mpr
      (fun h => hB (isUnit_blockDiag_right h))]

/-- Eliminating a full block of order zero gives the order of the Schur complement. -/
theorem detOrder_schur_zero {A Ai : Matrix m m (Laur D)}
    (hA : IsOrdDet A 0) (h₁ : A * Ai = 1) (h₂ : Ai * A = 1)
    (B : Matrix m n (Laur D)) (C : Matrix n m (Laur D)) (J : Matrix n n (Laur D)) :
    detOrder (fromBlocks A B C J) = detOrder (J - C * Ai * B) := by
  have he : fromBlocks A B C J =
      fromBlocks 1 0 (C * Ai) 1 * fromBlocks A 0 0 (J - C * Ai * B) *
        fromBlocks 1 (Ai * B) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero]
    rw [← Matrix.mul_assoc A Ai B, h₁, Matrix.one_mul, Matrix.mul_assoc C Ai A, h₂, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_assoc C Ai B]
    abel
  rw [he, detOrder_mul_right_zero (isOrdDet_upper (Ai * B)),
    detOrder_mul_left_zero (isOrdDet_lower (C * Ai)), detOrder_blockDiag_zero hA]

end Counting
