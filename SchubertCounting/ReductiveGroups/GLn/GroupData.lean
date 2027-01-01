module

public import SchubertCounting.ReductiveGroups.GLn.Reductive
public import SchubertCounting.ReductiveGroups.GLn.Borel
public import SchubertCounting.ReductiveGroups.GLn.MaximalTorus
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupData
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupPoints

/-!
# General linear groups with a torus and Borel subgroup

The coordinate Hopf algebra of `GL_n`, its diagonal torus, and its upper triangular
Borel subgroup form reductive group data over an algebraically closed field.

## Main definitions

* `ReductiveGroups.GLn.groupData`: reductive group data for the general linear group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Springer (1991), Chapters III and IV.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups.GLn

open TauCeti TauCeti.GeneralLinear

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)

/-- The general linear group with its diagonal torus and upper triangular Borel subgroup. -/
def groupData : ReductiveGroupData K where
  coordinateAlgebra := FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K n)
  torusIndex := ULift.{u} (Fin n)
  finiteIndex := inferInstance
  torusIdeal := torusIdeal K n
  borelIdeal := upperTriangularIdeal K n
  borel_le_torus := upperTriangularIdeal_le_torusIdeal K n
  isMaximalTorus := isMaximalTorus_torusIdeal K n
  isBorel := isBorel_upperTriangularIdeal K n
  torusSplit := torusRestriction K n
  split_surjective := torusRestriction_surjective K n
  split_eq_zero := torusRestriction_eq_zero_iff K n
  reductive := reductive K n

/-- The point group of the general-linear group data is the invertible matrix group. -/
def groupDataPointsEquiv : (groupData K n).points ≃* Matrix.GeneralLinearGroup (Fin n) K := by
  change WithConv (coordinateHopfAlgebra K n →ₐ[K] K) ≃* Matrix.GeneralLinearGroup (Fin n) K
  exact pointsMulEquiv n

/-- The Borel point subgroup is exactly the upper-triangular matrix subgroup. -/
theorem groupDataPoints_borel (g : (groupData K n).points) :
    g ∈ (groupData K n).borelPoints ↔
      (groupDataPointsEquiv K n g : Matrix (Fin n) (Fin n) K).IsUpperTriangular := by
  exact UpperTriangularIdeal.mem_upperTriangularIdeal_iff K n (CommAlgCat.of K K) g

end GLn
