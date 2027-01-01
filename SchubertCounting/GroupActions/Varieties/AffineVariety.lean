module

public import SchubertCounting.GroupActions.Varieties.Basic
public import SchubertCounting.GroupActions.Varieties.AffinePoints
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Ring.Associator

/-! # Affine varieties and polynomial charts

The spectrum of a reduced algebra of finite type over a field is a variety.
Polynomial coordinate rings provide the affine spaces used in flag-variety charts.

## Main definitions

* `GroupActions.affineVariety`: the variety associated to a reduced algebra of finite type.
* `GroupActions.affineSpaceVariety`: affine space with a finite coordinate index.

## Main results

* `GroupActions.affineVarietyPointsEquiv`: rational points as algebra homomorphisms.
* `GroupActions.affineSpaceVarietyPointsEquiv`: rational points as coordinate tuples.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace GroupActions

universe u

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]
  [IsReduced A] [Algebra.FiniteType K A]

/-- The spectrum of a reduced algebra of finite type over a field, as a variety. -/
noncomputable def affineVariety : GroupActions.Variety K where
  scheme := Spec (CommRingCat.of A)
  toSpec := Spec.map (CommRingCat.ofHom (algebraMap K A))
  locallyOfFiniteType := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- Rational points of an affine variety are algebra homomorphisms into the base field. -/
noncomputable def affineVarietyPointsEquiv :
    (affineVariety K A).points ≃ (A →ₐ[K] K) := affinePointsEquiv.symm

section Coordinates

universe v w

variable (k : Type (max v w)) [Field k] (ι : Type w) [Finite ι]

/-- Affine space over a field, with coordinates indexed by a finite type. -/
noncomputable abbrev affineSpaceVariety : GroupActions.Variety k :=
  affineVariety k (MvPolynomial ι k)

/-- Rational points of affine space are tuples of elements of its base field. -/
noncomputable def affineSpaceVarietyPointsEquiv :
    (affineSpaceVariety k ι).points ≃ (ι → k) := affineSpacePointsEquiv ι

end Coordinates

end GroupActions
