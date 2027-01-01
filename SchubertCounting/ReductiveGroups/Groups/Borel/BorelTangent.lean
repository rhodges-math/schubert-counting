module

public import SchubertCounting.ReductiveGroups.Groups.Borel.BorelQuotientReduced
public import SchubertCounting.ReductiveGroups.Groups.Borel.BorelPointsSolvable
public import SchubertCounting.ReductiveGroups.Groups.Tangents.SolvableTangent
public import SchubertCounting.ReductiveGroups.Groups.Tangents.ClosedSubgroupTangentInclusion
public import SchubertCounting.ReductiveGroups.Groups.RootCoordinates.BorelRootObstruction

/-!
# Borel Tangent

Solvability of the fixed original geometric Borel's tangent
and of its image in the original ambient tangent Lie algebra. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open WithConv

universe u
variable {K B : Type u} [Field K] [IsAlgClosed K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B]

/-- The quotient tangent of the given geometric Borel is solvable.
Its reducedness and point solvability are derived from the Borel condition. -/
theorem borelQuotient_tangent_isSolvable (J : TauCeti.HopfIdeal K B)
    (hJ : TauCeti.HopfIdeal.IsBorel K (CommHopfAlgCat.of K B) J) :
    LieAlgebra.IsSolvable (Derivation K (B ⧸ J.toIdeal)
      (TauCeti.Bialgebra.CounitAlgebra K (B ⧸ J.toIdeal) K)) := by
  let _ := borelQuotient_isReduced J hJ
  let _ := borelQuotient_points_isSolvable J hJ
  exact SolvableTangent.isSolvable_of_rational_points_isSolvable (K := K) (B := B ⧸ J.toIdeal)

/-- The Borel Lie subalgebra is the image of its quotient
differential in the tangent of the fixed original group. -/
theorem borel_tangentImage_isSolvable (J : TauCeti.HopfIdeal K B)
    (hJ : TauCeti.HopfIdeal.IsBorel K (CommHopfAlgCat.of K B) J) :
    LieAlgebra.IsSolvable
      (TauCeti.derivationCompLieHom (B := K)
        (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) J).hom).range := by
  let _ := borelQuotient_tangent_isSolvable J hJ
  infer_instance

end ReductiveGroups
