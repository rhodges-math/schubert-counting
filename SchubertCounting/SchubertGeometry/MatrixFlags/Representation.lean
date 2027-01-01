module

public import SchubertCounting.SchubertGeometry.MatrixFlags.Bases
public import SchubertCounting.SchubertGeometry.MatrixFlags.AdaptedBasis
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Matrix representatives of complete flags

An adapted basis, written as the columns of an invertible matrix, represents the original flag.

## Main results

* `SchubertGeometry.MatrixFlags.exists_matrixBasis_eq`: every coordinate-space basis is a column
  basis of an invertible matrix.
* `SchubertGeometry.MatrixFlags.exists_matrixFlag_eq`: every complete flag has an invertible
  matrix representative.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags

variable {K : Type*} [Field K] {n : ℕ}

/-- Every coordinate-space basis is the column basis of an invertible matrix. -/
theorem exists_matrixBasis_eq (b : Module.Basis (Fin n) K (Fin n → K)) :
    ∃ (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A), matrixBasis A hA = b := by
  classical
  let A := (Pi.basisFun K (Fin n)).toMatrix b
  let : Invertible A := Module.Basis.invertibleToMatrix (Pi.basisFun K (Fin n)) b
  have hA : IsUnit A := isUnit_of_invertible A
  refine ⟨A, hA, ?_⟩
  apply DFunLike.ext
  intro j
  rw [matrixBasis_apply]
  rfl

/-- Every complete flag is represented by the initial column spans of an invertible matrix. -/
theorem exists_matrixFlag_eq (F : CompleteFlag K n) :
    ∃ (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A), matrixFlag A hA = F := by
  obtain ⟨b, hb⟩ := F.exists_adapted_basis
  obtain ⟨A, hA, hAb⟩ := exists_matrixBasis_eq b
  exact ⟨A, hA, (congrArg CompleteFlag.ofBasis hAb).trans hb⟩

end SchubertGeometry.MatrixFlags
