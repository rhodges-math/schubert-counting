module

public import SchubertCounting.SchubertGeometry.MatrixFlags.CompleteFlags
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Complete flags of invertible matrices

The columns of an invertible matrix form an ordered basis. Its complete flag consists of
the spans of successive initial columns.

## Main definitions

* `SchubertGeometry.MatrixFlags.matrixBasis`: the column basis of an invertible matrix.
* `SchubertGeometry.MatrixFlags.matrixFlag`: its complete flag.

## Main results

* `SchubertGeometry.MatrixFlags.matrixBasis_apply`: the basis vectors are the matrix columns.
* `SchubertGeometry.MatrixFlags.matrixFlag_step`: each step spans the indicated initial columns.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The columns of an invertible matrix form an ordered basis of coordinate space. -/
noncomputable def matrixBasis (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    Module.Basis (Fin n) K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).map (A.toLinearEquiv' hA.invertible)

/-- The basis vector at an index is the corresponding matrix column. -/
theorem matrixBasis_apply (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) (j : Fin n) :
    matrixBasis A hA j = A.col j := by
  classical
  simp only [matrixBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change A *ᵥ (Pi.single j 1) = A.col j
  exact Matrix.mulVec_single_one A j

/-- The complete flag of an invertible matrix is the flag of its column basis. -/
noncomputable def matrixFlag (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    CompleteFlag K n :=
  CompleteFlag.ofBasis (matrixBasis A hA)

/-- Each step of a matrix flag spans precisely the initial columns. -/
theorem matrixFlag_step (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A)
    (p : Fin (n + 1)) :
    (matrixFlag A hA).step p =
      Submodule.span K ((fun j : Fin n => A.col j) ''
        {j : Fin n | j.castSucc < p}) := by
  simp only [matrixFlag, CompleteFlag.ofBasis_step, Module.Basis.flag, matrixBasis_apply]

end SchubertGeometry.MatrixFlags
