module

public import SchubertCounting.GroupActions.Varieties.AffineGroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.FiveLemma
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Injective
public import Mathlib.Tactic.Observe
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Basic
public import TauCeti.CategoryTheory.Thin
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Data.Finset.Image
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Flat.Tower
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Module.TensorProduct
public import TauCeti.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.Topology.Sheaves.Presheaf
public import TauCeti.Topology.Sheaves.SheafCondition.Sites
import all TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic

/-! # Reduced closed subgroup varieties

A reduced Hopf quotient of a reduced finite-type Hopf algebra defines a closed group
subvariety. Its rational points identify with the subgroup cut out by the Hopf ideal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace GroupActions

noncomputable section

universe u

variable {K : Type u} [Field K]
  (A : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} K) [IsReduced A]
  (I : TauCeti.HopfIdeal K A) [IsReduced (A ⧸ I.toIdeal)]

/-- A reduced quotient Hopf algebra defines an affine closed subgroup variety. -/
def closedSubgroupVariety : Variety K := affineVariety K (A ⧸ I.toIdeal)

/-- The quotient Hopf algebra gives the closed subgroup variety its group structure. -/
instance closedSubgroupVarietyGroup : GrpObj (closedSubgroupVariety A I).toOver := by
  change GrpObj ((Spec (CommRingCat.of (A ⧸ I.toIdeal))).asOver
    (Spec (CommRingCat.of K)))
  infer_instance

/-- The coordinate quotient induces the closed subgroup inclusion. -/
def closedSubgroupInclusion :
    (closedSubgroupVariety A I).toOver ⟶ (affineVariety K A).toOver :=
  (TauCeti.CommHopfAlgCat.quotientSpecι A.obj I).hom.hom

private theorem closedSubgroupInclusion_left :
    (closedSubgroupInclusion A I).left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.toIdeal)) := rfl

/-- The coordinate-quotient inclusion is a closed immersion. -/
instance closedSubgroupInclusion_isClosed :
    IsClosedImmersion (closedSubgroupInclusion A I).left :=
  TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecι A.obj I

/-- The closed subgroup inclusion preserves multiplication. -/
instance closedSubgroupInclusion_isMonHom : IsMonHom (closedSubgroupInclusion A I) := by
  change IsMonHom (TauCeti.CommHopfAlgCat.quotientSpecι A.obj I).hom.hom
  infer_instance

/-- Rational points of the closed variety identify with the Hopf-ideal point subgroup. -/
def closedSubgroupPointsMulEquiv :
    (closedSubgroupVariety A I).points ≃*
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup A.obj I (CommAlgCat.of K K) :=
  (affineGroupPointsMulEquiv K (A ⧸ I.toIdeal)).symm.trans
    (MonoidHom.ofInjective
      (f := (TauCeti.CommHopfAlgCat.quotientPointsHom A.obj I (CommAlgCat.of K K)).hom)
      (TauCeti.CommHopfAlgCat.quotientPointsHom_injective _ _ _))

omit [IsReduced A] in
private theorem closedSubgroupPoints_coe (x : (closedSubgroupVariety A I).points) :
    (closedSubgroupPointsMulEquiv A I x : WithConv (A →ₐ[K] K)) =
      TauCeti.CommHopfAlgCat.quotientPointsHom A.obj I (CommAlgCat.of K K)
        (WithConv.toConv (affinePointsEquiv.symm x)) := rfl

end

end GroupActions
