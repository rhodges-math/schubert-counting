module

public import SchubertCounting.GroupActions.Varieties.PointMonoids
public import SchubertCounting.GroupActions.Varieties.AffineGroup

/-! # The canonical affine monoid unit

Mathlib constructs the affine monoid directly from a bialgebra. Its unit is the
counit point and is the same unit inherited by the affine group of a Hopf algebra.
-/

@[expose] public section

noncomputable section
namespace GroupActions

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u
variable (K H : Type u) [Field K] [CommRing H] [Bialgebra K H]
  [IsReduced H] [Algebra.FiniteType K H]

/-- The bialgebra gives its affine variety Mathlib's canonical monoid object. -/
instance affineVarietyMonoid : MonObj (affineVariety K H).toOver := by
  change MonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of K)))
  infer_instance

/-- The monoid unit point is the counit algebra point. -/
theorem affineMonoidPoints_one :
    (affineVarietyPointsEquiv K H).symm (Bialgebra.counitAlgHom K H) =
      (1 : (affineVariety K H).points) := by
  apply (affineVariety K H).pointsEquivOverHom.injective
  rw [Variety.pointsEquivOverHom_monoid_one]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K H).toRingHom) =
    (CartesianMonoidalCategory.toUnit
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))).left ≫
        η[((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of K)))].left
  rw [Over.toUnit_left, AlgebraicGeometry.one_spec_asOver_spec_left]
  exact (Category.id_comp _).symm

end GroupActions
