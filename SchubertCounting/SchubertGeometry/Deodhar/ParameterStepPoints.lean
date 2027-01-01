module

public import SchubertCounting.SchubertGeometry.Deodhar.ParameterSteps

/-! # Coordinates of successive parameter varieties

The increasing-step identification retains each parameter coordinate and commutes with
projection from the parameters of the full word.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupActions BruhatIntervals
open CartesianMonoidalCategory MonoidalCategory
attribute [local irreducible] SchubertGeometry.deodharPositiveStepIso
noncomputable section
namespace SchubertGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K) {word : List G.rootBase.support}
  (expression : Subexpression word)

/-- An increasing-step identification retains the coordinate at each old position. -/
theorem deodharPositiveStep_coord (n : Fin word.length)
    (hn : n ∈ positiveSteps (ReductiveGroups.weylCoxeterSystem G.rootBase) expression)
    (x : (deodharParameters G (expression.take (n.val + 1))).points)
    (j : deodharIndex G (expression.take n.val)) :
    affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take n.val))
      (Variety.mapPoints (deodharParameterInclusion G (expression.take n.val))
        (Variety.mapPoints (deodharPositiveStepIso G expression n hn).hom x)) j =
      affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take (n.val + 1)))
        (Variety.mapPoints (deodharParameterInclusion G (expression.take (n.val + 1))) x)
        ((deodharStepIndexPositive G expression n hn).symm j) := by
  have hc : affineSpaceVarietyPointsEquiv K
      (deodharIndex G (expression.take n.val))
      (Variety.mapPoints ((deodharPositiveStepIso G expression n hn).hom ≫
        deodharParameterInclusion G (expression.take n.val)) x) j =
      affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take (n.val + 1)))
        (Variety.mapPoints (deodharParameterInclusion G (expression.take (n.val + 1))) x)
        ((deodharStepIndexPositive G expression n hn).symm j) := by
    unfold deodharPositiveStepIso
    exact coordinateReindexIso_points K (deodharStepIndexPositive G expression n hn)
      (deodharEqualPositions G (expression.take (n.val + 1)))
      (deodharEqualPositions G (expression.take n.val))
      (deodharEqualPositions_positive G expression n hn) x j
  have he := Variety.mapPoints_comp
    (X := deodharParameters G (expression.take (n.val + 1)))
    (Y := deodharParameters G (expression.take n.val))
    (Z := affineSpaceVariety K (deodharIndex G (expression.take n.val)))
    (deodharPositiveStepIso G expression n hn).hom
    (deodharParameterInclusion G (expression.take n.val)) x
  exact (congrArg (fun y => affineSpaceVarietyPointsEquiv K
    (deodharIndex G (expression.take n.val)) y j) he).symm.trans hc

end SchubertGeometry
