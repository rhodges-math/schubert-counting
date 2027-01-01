module

public import SchubertCounting.SchubertGeometry.Deodhar.ParameterSelectedCoordinates

/-! # Selected-step prefix projection

The product decompositions at decreasing and omitted steps commute with the morphisms
that forget parameters after an initial subword.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupActions BruhatIntervals
open CartesianMonoidalCategory MonoidalCategory
attribute [local irreducible] SchubertGeometry.deodharNegativeStepIso
  SchubertGeometry.deodharEqualStepIso
noncomputable section
namespace SchubertGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K) {word : List G.rootBase.support}
  (expression : Subexpression word)

private theorem selectedProjection (n : Fin word.length)
    (hn : n ∈ equalSteps (ReductiveGroups.weylCoxeterSystem G.rootBase) expression ∨
      n ∈ negativeSteps (ReductiveGroups.weylCoxeterSystem G.rootBase) expression)
    (f : (deodharParameters G (expression.take (n.val + 1))).toOver ⟶
      (deodharParameters G (expression.take n.val)).toOver)
    (hf : ∀ (x : (deodharParameters G (expression.take (n.val + 1))).points)
      (j : deodharIndex G (expression.take n.val)),
      affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take n.val))
        (Variety.mapPoints (X := deodharParameters G (expression.take n.val))
          (Y := affineSpaceVariety K (deodharIndex G (expression.take n.val)))
          (deodharParameterInclusion G (expression.take n.val))
          (Variety.mapPoints (X := deodharParameters G (expression.take (n.val + 1)))
            (Y := deodharParameters G (expression.take n.val)) f x)) j =
      affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take (n.val + 1)))
        (Variety.mapPoints (X := deodharParameters G (expression.take (n.val + 1)))
          (Y := affineSpaceVariety K (deodharIndex G (expression.take (n.val + 1))))
          (deodharParameterInclusion G (expression.take (n.val + 1))) x)
        ((deodharStepIndexSelected G expression n hn).symm (Sum.inl j))) :
    deodharParameterProjection G expression (n.val + 1) ≫ f =
      deodharParameterProjection G expression n.val := by
  apply Variety.mapPoints_injective (X := deodharParameters G expression)
    (Y := deodharParameters G (expression.take n.val))
  funext x
  apply Variety.mapPoints_injective_of_mono
    (X := deodharParameters G (expression.take n.val))
    (Y := affineSpaceVariety K (deodharIndex G (expression.take n.val)))
    (deodharParameterInclusion G (expression.take n.val))
  apply (affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take n.val))).injective
  funext j
  have hp := Variety.mapPoints_comp (X := deodharParameters G expression)
    (Y := deodharParameters G (expression.take (n.val + 1)))
    (Z := deodharParameters G (expression.take n.val))
    (deodharParameterProjection G expression (n.val + 1)) f x
  have hc := hf (Variety.mapPoints (X := deodharParameters G expression)
    (Y := deodharParameters G (expression.take (n.val + 1)))
    (deodharParameterProjection G expression (n.val + 1)) x) j
  have hnew := deodharParameterProjection_coord G expression (n.val + 1) x
    ((deodharStepIndexSelected G expression n hn).symm (Sum.inl j))
  have hold := deodharParameterProjection_coord G expression n.val x j
  have hi : deodharTakeIndex G expression (n.val + 1)
      ((deodharStepIndexSelected G expression n hn).symm (Sum.inl j)) =
      deodharTakeIndex G expression n.val j := by
    apply ULift.ext
    apply Subtype.ext
    apply Fin.ext
    exact (deodharStepIndexSelected_val G expression n hn).1 j
  have hcoord := congrArg (fun k => affineSpaceVarietyPointsEquiv K
    (deodharIndex G expression)
      (Variety.mapPoints (X := deodharParameters G expression)
        (Y := affineSpaceVariety K (deodharIndex G expression))
        (deodharParameterInclusion G expression) x) k) hi
  exact (congrArg (fun y : (deodharParameters G (expression.take n.val)).points =>
    affineSpaceVarietyPointsEquiv K (deodharIndex G (expression.take n.val))
      (Variety.mapPoints (X := deodharParameters G (expression.take n.val))
        (Y := affineSpaceVariety K (deodharIndex G (expression.take n.val)))
        (deodharParameterInclusion G (expression.take n.val)) y) j) hp).trans
          (hc.trans (hnew.trans (hcoord.trans hold.symm)))

end SchubertGeometry
