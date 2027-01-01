module

public import SchubertCounting.SchubertGeometry.MatrixFlags.Action
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Upper triangular matrices and flag stabilizers

An invertible matrix fixes the standard complete flag exactly when it is upper triangular.
Consequently, multiplying a matrix on the right by an invertible upper triangular matrix
preserves its column flag.

## Main results

* `SchubertGeometry.MatrixFlags.matrixFlag_eq_standardFlag_iff`: upper triangular matrices are
  exactly the representatives of the standard flag.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Membership in a standard flag step means vanishing of all later coordinates. -/
theorem mem_standardFlag_step (p : Fin (n + 1)) (x : Fin n → K) :
    x ∈ (CompleteFlag.standardFlag (K := K)).step p ↔
      ∀ i : Fin n, p ≤ i.castSucc → x i = 0 := by
  exact (Pi.basisFun K (Fin n)).mem_flag_iff_repr_eq_zero

/-- The matrix flag is standard exactly when the matrix is upper triangular. -/
theorem matrixFlag_eq_standardFlag_iff (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    matrixFlag A hA = CompleteFlag.standardFlag ↔ A.IsUpperTriangular := by
  classical
  constructor
  · intro h i j hji
    have hmem : A.col j ∈ (matrixFlag A hA).step j.succ := by
      rw [← matrixBasis_apply A hA j]
      exact (matrixBasis A hA).self_mem_flag (show j.castSucc < j.succ from Nat.lt_succ_self _)
    rw [h] at hmem
    exact (mem_standardFlag_step j.succ (A.col j)).mp hmem i
      (show j.succ ≤ i.castSucc from hji)
  · intro h
    apply CompleteFlag.ext
    intro p
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [matrixFlag_step]
      apply Submodule.span_le.mpr
      rintro x ⟨j, hj, rfl⟩
      apply (mem_standardFlag_step p (A.col j)).mpr
      intro i hi
      exact h (i := i) (j := j)
        (show j.val < i.val from Nat.lt_of_lt_of_le hj hi)
    · rw [CompleteFlag.step_finrank, CompleteFlag.step_finrank]

/-- A matrix flag is the transport of the standard flag by its matrix linear equivalence. -/
theorem matrixFlag_eq_transport_standardFlag (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    matrixFlag A hA = CompleteFlag.transport CompleteFlag.standardFlag
      (A.toLinearEquiv' hA.invertible) :=
  CompleteFlag.ofBasis_map_eq_transport (Pi.basisFun K (Fin n)) _

/-- Two invertible matrices represent the same flag exactly when their change of basis is upper
triangular. -/
theorem matrixFlag_eq_iff_upperTriangular
    (A B : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) (hB : IsUnit B) :
    matrixFlag A hA = matrixFlag B hB ↔ (A⁻¹ * B).IsUpperTriangular := by
  have hC : IsUnit (A⁻¹ * B) := (Matrix.isUnit_nonsing_inv_iff.mpr hA).mul hB
  have hprod : A * (A⁻¹ * B) = B :=
    Matrix.mul_nonsing_inv_cancel_left A B ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hflags : CompleteFlag.transport (matrixFlag (A⁻¹ * B) hC)
      (A.toLinearEquiv' hA.invertible) = matrixFlag B hB := by
    simpa only [hprod] using (matrixFlag_left_mul A (A⁻¹ * B) hA hC).symm
  have hiff : matrixFlag A hA = matrixFlag B hB ↔
      CompleteFlag.standardFlag = matrixFlag (A⁻¹ * B) hC := by
    constructor
    · intro h
      apply CompleteFlag.transport_injective (A.toLinearEquiv' hA.invertible)
      exact (matrixFlag_eq_transport_standardFlag A hA).symm.trans (h.trans hflags.symm)
    · intro h
      exact (matrixFlag_eq_transport_standardFlag A hA).trans
        ((congrArg (fun F => CompleteFlag.transport F (A.toLinearEquiv' hA.invertible)) h).trans
          hflags)
  exact hiff.trans (eq_comm.trans (matrixFlag_eq_standardFlag_iff (A⁻¹ * B) hC))

end SchubertGeometry.MatrixFlags
