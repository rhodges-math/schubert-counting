module

public import SchubertCounting.GroupActions.Varieties.AffineMulComplement
public import SchubertCounting.GroupActions.Varieties.AffineMulEtale
public import SchubertCounting.GroupActions.Varieties.AffineQuotientPoints
public import SchubertCounting.GroupActions.Varieties.ReductiveVariety
public import SchubertCounting.GroupActions.Varieties.AffineOpen
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupOppositePoints
import all TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat

/-!
# The big cell in a reductive group

Multiplication embeds the opposite unipotent subgroup times the Borel as an open subvariety
of the reductive group. Complementary tangent images give etaleness, while disjoint subgroup
points give universal injectivity.

## Main definitions

* `SchubertGeometry.bigCellCoordinate`: the restricted multiplication coordinate map.
* `SchubertGeometry.bigCellVariety`: the affine product of the two subgroup varieties.
* `SchubertGeometry.bigCellMorphism`: multiplication over the base field.

## Main results

* `SchubertGeometry.bigCellMorphism_isOpen`: the big-cell open immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace SchubertGeometry

noncomputable section

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K)

omit [IsAlgClosed K] [CharZero K] in
/-- The coordinate algebra of the reductive group is smooth. -/
private theorem bigCellGroupSmooth : Algebra.Smooth K G.coordinateAlgebra := G.reductive.smooth
/-- The coordinate algebra of the opposite unipotent subgroup is smooth. -/
private theorem bigCellUnipotentSmooth : Algebra.Smooth K G.oppositeUnipotentAlgebra :=
  G.oppositeUnipotent_smooth
omit [CharZero K] in
/-- The coordinate algebra of the Borel subgroup is smooth. -/
private theorem bigCellBorelSmooth : Algebra.Smooth K G.borelAlgebra := G.borel_smooth

attribute [local instance] bigCellGroupSmooth bigCellUnipotentSmooth bigCellBorelSmooth

/-- The coordinate algebra of the opposite unipotent subgroup times the Borel is smooth. -/
theorem bigCellProductSmooth :
    Algebra.Smooth K (G.oppositeUnipotentAlgebra ⊗[K] G.borelAlgebra) :=
  Algebra.Smooth.comp K G.oppositeUnipotentAlgebra _

attribute [local instance] bigCellProductSmooth

omit [IsAlgClosed K] [CharZero K] in
/-- The coordinate algebra of the reductive group is reduced. -/
private theorem bigCellGroupReduced : IsReduced G.coordinateAlgebra :=
  TauCeti.isReduced_of_smooth K G.coordinateAlgebra
/-- The coordinate algebra of the opposite unipotent subgroup is reduced. -/
private theorem bigCellUnipotentReduced : IsReduced G.oppositeUnipotentAlgebra :=
  TauCeti.isReduced_of_smooth K G.oppositeUnipotentAlgebra
/-- The coordinate algebra of the opposite unipotent subgroup times the Borel is reduced. -/
theorem bigCellProductReduced :
    IsReduced (G.oppositeUnipotentAlgebra ⊗[K] G.borelAlgebra) :=
  TauCeti.isReduced_of_smooth K (G.oppositeUnipotentAlgebra ⊗[K] G.borelAlgebra)

attribute [local instance] bigCellGroupReduced bigCellUnipotentReduced bigCellProductReduced

/-- The coordinate map of multiplication from the opposite unipotent subgroup and the Borel. -/
def bigCellCoordinate : G.coordinateAlgebra →ₐ[K]
    G.oppositeUnipotentAlgebra ⊗[K] G.borelAlgebra :=
  GroupActions.affineMulMap
    (CommHopfAlgCat.mkQuotient
      (CommHopfAlgCat.of K G.coordinateAlgebra) G.oppositeUnipotentIdeal).hom.toAlgHom
    (CommHopfAlgCat.mkQuotient
      (CommHopfAlgCat.of K G.coordinateAlgebra) G.borelIdeal).hom.toAlgHom

private theorem bigCellCoordinate_etale : (bigCellCoordinate G).toRingHom.Etale := by
  let qI : G.coordinateAlgebra →ₐc[K] G.oppositeUnipotentAlgebra :=
    (CommHopfAlgCat.mkQuotient
      (CommHopfAlgCat.of K G.coordinateAlgebra) G.oppositeUnipotentIdeal).hom
  let qJ : G.coordinateAlgebra →ₐc[K] G.borelAlgebra := (CommHopfAlgCat.mkQuotient
    (CommHopfAlgCat.of K G.coordinateAlgebra) G.borelIdeal).hom
  have hbij : Function.Bijective (GroupActions.affineMulTangent qI qJ) :=
    GroupActions.affineMulTangent_bijective_of_isCompl qI qJ
      (CommHopfAlgCat.mkQuotient_surjective _ _)
      (CommHopfAlgCat.mkQuotient_surjective _ _) G.oppositeUnipotent_isCompl_borel
  exact GroupActions.affineMulMap_etale qI qJ hbij

/-- The affine variety of the opposite unipotent subgroup times the Borel. -/
def bigCellVariety : GroupActions.Variety K :=
  GroupActions.affineVariety K (G.oppositeUnipotentAlgebra ⊗[K] G.borelAlgebra)

/-- Multiplication from the opposite unipotent subgroup times the Borel into the group. -/
def bigCellMorphism : (bigCellVariety G).toOver ⟶ (GroupActions.reductiveVariety G).toOver :=
  (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (bigCellCoordinate G)).op

/-- Opposite unipotent times Borel multiplication is an open immersion. -/
instance bigCellMorphism_isOpen : IsOpenImmersion (bigCellMorphism G).left :=
  affineOpenImmersion_of_points (bigCellCoordinate G) (bigCellCoordinate_etale G)
    (GroupActions.quotientMulMap_injective G.oppositeUnipotentIdeal G.borelIdeal
      G.oppositeUnipotentPoints_disjoint)

end

end SchubertGeometry
