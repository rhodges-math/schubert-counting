module

public import SchubertCounting.Paper.CountingGaussTransferTensor
public import SchubertCounting.Paper.CountingGaussTransferChart
public import SchubertCounting.Paper.CountingIncidenceOperator

/-!
# Cyclic incidence after a splitting representation

Applying the splitting representation to a supported source turns a
left-right update into the tensor update. The opposite-ring convention for
column coefficients is exactly the transpose of the right multiplier.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix MulOpposite
open scoped Kronecker

variable {D F c : Type*} [Ring D] [CommRing F] [Fintype c] [DecidableEq c]

/-- The transpose of a splitting representation is a ring map on the
opposite coefficient ring. -/
def transposeSplitHom (φ : D →+* Matrix c c F) : Dᵐᵒᵖ →+* Matrix c c F where
  toFun a := (φ (unop a))ᵀ
  map_zero' := by rw [unop_zero, map_zero, Matrix.transpose_zero]
  map_one' := by rw [unop_one, map_one, Matrix.transpose_one]
  map_add' a b := by rw [unop_add, map_add, Matrix.transpose_add]
  map_mul' a b := by rw [unop_mul, map_mul, Matrix.transpose_mul]

variable {n : ℕ} {z : Equiv.Perm (Fin n)}

/-- The split image of the lower triangular incidence equation is exactly the
row-wise tensor action on its matrix-valued source entries. -/
theorem split_sandwich_rowVec (φ : D →+* Matrix c c F)
    (X Y : Matrix (Fin n) (Fin n) D) (s : AllowedPos z → D) (e : LowerPos n) :
    (φ ((X * supportedMatrix s * Y) e.row e.col))ᵀ.vec =
      ∑ f : AllowedPos z, (φ (X e.row f.1.row) ⊗ₖ (φ (Y f.1.col e.col))ᵀ) *ᵥ (φ (s f))ᵀ.vec := by
  rw [mul_supportedMatrix_mul_apply, map_sum, Matrix.transpose_sum, Matrix.vec_sum]
  simp only [map_mul, kronecker_mulVec_row_vec, Matrix.transpose_transpose]

end Counting.Incidence
