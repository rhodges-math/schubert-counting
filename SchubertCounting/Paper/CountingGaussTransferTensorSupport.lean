module

public import SchubertCounting.Paper.CountingIncidenceOperator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Composition

/-!
# The polynomial inverse on the tensor support

The two tensor factors can be regarded as coefficients in a single
ordinary matrix ring. The support restriction is still unitriangular, so
the same polynomial inverse proves the uniform bound.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix Incidence
open scoped Kronecker

variable {R c : Type*} [CommRing R]
variable [Fintype c] [DecidableEq c]
variable {n : ℕ} {z : Equiv.Perm (Fin n)}

local notation "BIdx" => (c × c)
local notation "SIdx" => (AllowedPos z × BIdx)

omit [Fintype c] [DecidableEq c] in
/-- The two-factor incidence on ordinary split block entries. -/
def tensorIncidence (z : Equiv.Perm (Fin n))
    (X Y : Matrix (Fin n) (Fin n) (Matrix c c R)) :
    Matrix (LowerPos n × BIdx) (AllowedPos z × BIdx) R :=
  fun p q => (X p.1.row q.1.1.row ⊗ₖ (Y q.1.1.col p.1.col)ᵀ) p.2 q.2

/-- The block matrix whose block `(i, j)` is `X i j` tensored with the identity. -/
def leftTensor (X : Matrix (Fin n) (Fin n) (Matrix c c R)) :
    Matrix (Fin n) (Fin n) (Matrix BIdx BIdx R) :=
  fun i j => X i j ⊗ₖ (1 : Matrix c c R)

/-- The block matrix whose block `(i, j)` is the identity tensored with the transpose of
`Y i j`. -/
def rightTensor (Y : Matrix (Fin n) (Fin n) (Matrix c c R)) :
    Matrix (Fin n) (Fin n) (Matrix BIdx BIdx R) :=
  fun i j => (1 : Matrix c c R) ⊗ₖ (Y i j)ᵀ

private theorem leftTensor_lowerUni {X : Matrix (Fin n) (Fin n) (Matrix c c R)}
    (hX : IsLowerUni X) : IsLowerUni (leftTensor X) :=
  ⟨fun i j hij => by rw [leftTensor, hX.1 i j hij, zero_kronecker],
    fun i => by rw [leftTensor, hX.2 i, one_kronecker_one]⟩

private theorem rightTensor_lowerUni {Y : Matrix (Fin n) (Fin n) (Matrix c c R)}
    (hY : IsLowerUni Y) : IsLowerUni (rightTensor Y) :=
  ⟨fun i j hij => by rw [rightTensor, hY.1 i j hij, transpose_zero, kronecker_zero],
    fun i => by rw [rightTensor, hY.2 i, transpose_one, one_kronecker_one]⟩

/-- The packed polynomial inverse on the allowed support. -/
def tensorSupportInverse (z : Equiv.Perm (Fin n))
    (X Y : Matrix (Fin n) (Fin n) (Matrix c c R)) :
    Matrix (AllowedPos z × BIdx) (AllowedPos z × BIdx) R :=
  compRingEquiv (AllowedPos z) BIdx R (supportInverse (leftTensor X) (rightTensor Y))

/-- Restricting the split incidence to the allowed support gives the
ordinary block-flattening of the unitriangular support square. -/
theorem tensorSupport_eq (X Y : Matrix (Fin n) (Fin n) (Matrix c c R)) :
    (tensorIncidence z X Y).submatrix (fun j : SIdx => (j.1.1, j.2)) id =
      compRingEquiv (AllowedPos z) BIdx R (supportSquare (leftTensor X) (rightTensor Y)) := by
  apply Matrix.ext
  intro i j
  change (X i.1.1.row j.1.1.row ⊗ₖ (Y j.1.1.col i.1.1.col)ᵀ) i.2 j.2 =
    ((X i.1.1.row j.1.1.row ⊗ₖ (1 : Matrix c c R)) *
        ((1 : Matrix c c R) ⊗ₖ (Y j.1.1.col i.1.1.col)ᵀ)) i.2 j.2
  rw [← mul_kronecker_mul, mul_one, one_mul]

/-- The polynomial support inverse is a left inverse. -/
theorem tensorSupportInverse_mul (X Y : Matrix (Fin n) (Fin n) (Matrix c c R))
    (hX : IsLowerUni X) (hY : IsLowerUni Y) :
    tensorSupportInverse z X Y *
        (tensorIncidence z X Y).submatrix (fun j : SIdx => (j.1.1, j.2)) id = 1 := by
  rw [tensorSupport_eq, tensorSupportInverse, ← map_mul,
    supportInverse_mul_square (leftTensor_lowerUni hX) (rightTensor_lowerUni hY), map_one]

end Counting.GaussSeries
