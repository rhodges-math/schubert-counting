module

public import SchubertCounting.SchubertGeometry.MatrixFlags.Bases
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Linear changes of coordinates on complete flags

An invertible linear map transports each subspace of a complete flag.
For matrix flags, this transport is left multiplication of the representing matrix.

## Main definitions

* `SchubertGeometry.MatrixFlags.CompleteFlag.transport`: transport along a linear equivalence.

## Main results

* `SchubertGeometry.MatrixFlags.CompleteFlag.transport_trans`: successive coordinate changes
  compose.
* `SchubertGeometry.MatrixFlags.matrixFlag_left_mul`: left multiplication transports matrix flags.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags

namespace CompleteFlag

variable {K : Type*} [DivisionRing K] {n : ℕ}

/-- Transport each subspace of a complete flag along an invertible linear map. -/
def transport (F : CompleteFlag K n) (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    CompleteFlag K n where
  step j := (F.step j).map e.toLinearMap
  step_zero := by rw [F.step_zero, Submodule.map_bot]
  step_last := by
    change (Submodule.orderIsoMapComap e) (F.step (Fin.last n)) = ⊤
    rw [F.step_last, (Submodule.orderIsoMapComap e).map_top]
  step_covBy i := Submodule.map_covBy_of_injective e.injective (F.step_covBy i)

/-- Each step of a transported flag is the image of the corresponding original step. -/
theorem transport_step (F : CompleteFlag K n) (e : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (j : Fin (n + 1)) :
    (transport F e).step j = (F.step j).map e.toLinearMap :=
  rfl

/-- Transport by the identity preserves a complete flag. -/
theorem transport_refl (F : CompleteFlag K n) :
    transport F (LinearEquiv.refl K (Fin n → K)) = F := by
  apply ext
  intro j
  simp only [transport_step, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Successive transports are transport along the composite linear equivalence. -/
theorem transport_trans (F : CompleteFlag K n)
    (e f : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    transport (transport F e) f = transport F (e.trans f) := by
  apply ext
  intro j
  exact (Submodule.map_comp e.toLinearMap f.toLinearMap (F.step j)).symm

/-- Transport along an equivalence and its inverse preserves a complete flag. -/
theorem transport_symm (F : CompleteFlag K n) (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    transport (transport F e) e.symm = F := by
  rw [transport_trans, e.self_trans_symm, transport_refl]

/-- Transport by a linear equivalence is injective on complete flags. -/
theorem transport_injective (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    Function.Injective (fun F : CompleteFlag K n => transport F e) := by
  intro F H h
  have h' := congrArg (fun J => transport J e.symm) h
  simpa only [transport_symm] using h'

/-- The flag of the image basis is the transport of the original basis flag. -/
theorem ofBasis_map_eq_transport (b : Module.Basis (Fin n) K (Fin n → K))
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    ofBasis (b.map e) = transport (ofBasis b) e := by
  apply ext
  intro p
  exact b.flag_map e p

end CompleteFlag

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Left multiplication transports the column basis by the left matrix's linear equivalence. -/
theorem matrixBasis_mul (L A : Matrix (Fin n) (Fin n) K)
    (hL : IsUnit L) (hA : IsUnit A) :
    matrixBasis (L * A) (hL.mul hA) =
      (matrixBasis A hA).map (L.toLinearEquiv' hL.invertible) := by
  classical
  apply DFunLike.ext
  intro j
  rw [matrixBasis_apply, Module.Basis.map_apply, matrixBasis_apply]
  ext i
  change (L * A) i j = (L *ᵥ A.col j) i
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col, Matrix.transpose_apply]

/-- Left multiplication of an invertible matrix transports its complete flag. -/
theorem matrixFlag_left_mul (L A : Matrix (Fin n) (Fin n) K)
    (hL : IsUnit L) (hA : IsUnit A) :
    matrixFlag (L * A) (hL.mul hA) =
      CompleteFlag.transport (matrixFlag A hA) (L.toLinearEquiv' hL.invertible) := by
  rw [matrixFlag, matrixBasis_mul, matrixFlag]
  exact CompleteFlag.ofBasis_map_eq_transport _ _

/-- Multiplication of matrix units transports flags by their canonical linear equivalences. -/
theorem matrixFlag_mul_units (A B : GL (Fin n) K) :
    matrixFlag (A * B) (A * B).isUnit = CompleteFlag.transport (matrixFlag B B.isUnit)
      (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv := by
  have hlinear : (A : Matrix (Fin n) (Fin n) K).toLinearEquiv' A.isUnit.invertible =
      (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv := by
    ext v i
    rfl
  simpa only [Matrix.GeneralLinearGroup.coe_mul, hlinear] using
    matrixFlag_left_mul (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin n) K)
      A.isUnit B.isUnit

end SchubertGeometry.MatrixFlags
