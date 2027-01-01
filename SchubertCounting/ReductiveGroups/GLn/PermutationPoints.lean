module

public import SchubertCounting.ReductiveGroups.GLn.GroupData
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Group.Units.Hom

/-!
# Permutation points of the general linear group

The matrix homomorphism uses the column-to-row convention: column `j` has its unit entry in
row `σ j`. The point is obtained through the canonical point equivalence.
-/

@[expose] public section

namespace ReductiveGroups.GLn

noncomputable section

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)

/-- A coordinate permutation gives its permutation-matrix point in the general linear group. -/
def permutationPoint : Equiv.Perm (Fin n) →* (groupData K n).points :=
  (groupDataPointsEquiv K n).symm.toMonoidHom.comp
    (Matrix.permMatrixHom (R := K)).toHomUnits

/-- The permutation point has its canonical permutation matrix. -/
theorem permutationPoint_matrix (σ : Equiv.Perm (Fin n)) :
    (groupDataPointsEquiv K n (permutationPoint K n σ) : Matrix (Fin n) (Fin n) K) =
      Matrix.permMatrixHom (R := K) σ := by
  change ((groupDataPointsEquiv K n) ((groupDataPointsEquiv K n).symm _) :
    Matrix (Fin n) (Fin n) K) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end

end ReductiveGroups.GLn
