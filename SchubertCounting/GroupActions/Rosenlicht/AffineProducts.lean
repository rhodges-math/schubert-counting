module

public import SchubertCounting.GroupActions.Rosenlicht.TensorDomains
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology

/-!
# Integral affine products

An integral affine scheme of finite type over an algebraically closed field is
geometrically integral. Its product with an integral locally noetherian scheme
over the same field is therefore integral.

## Main results

* `geometricallyIntegral_affine`: an integral affine algebra gives a geometrically integral scheme.
-/

@[expose] public section

namespace GroupActions

noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct

universe u

private instance integral_isoClosed :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) (IsIntegral ·) :=
  ⟨fun e h ↦ by
    have : IsIntegral _ := h
    exact IsIntegral.of_isIso e.hom⟩

variable {K A : Type u} [Field K] [IsAlgClosed K]
variable [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]

/-- An integral affine scheme of finite type over an algebraically closed field is
geometrically integral over that field. -/
theorem geometricallyIntegral_affine :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  constructor
  apply (geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := IsIntegral) (R := K)
    (f := Spec.map (CommRingCat.ofHom (algebraMap K A)))).mpr
  intro L _ _
  have : IsDomain (A ⊗[K] L) := isDomain_tensorProduct
  exact IsIntegral.of_isIso (pullbackSpecIso (CommRingCat.of K)
    (CommRingCat.of A) (CommRingCat.of L)).inv

end

end GroupActions
