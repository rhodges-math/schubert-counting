module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import SchubertCounting.FlagVarieties.Foundations.Schemes.ProjectiveLineAlgebra
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology

/-!
# The projective line and morphisms from a framed quotient

The target is the scheme `Proj R[X₀,X₁]` with its standard grading.
A unimodular ordered pair of global sections evaluates `X₀` and `X₁` and
therefore defines a scheme morphism through Mathlib's `fromOfGlobalSections`.
The order is the order of the two inputs to the quotient; no dualization or
coordinate swap is inserted. Global coprimality is an explicit premise: generation of a
trivial quotient sheaf on a nonaffine scheme does not by itself give
Bézout coefficients in the ring of global sections.

The affine-local passage from a framed quotient to such a pair is
`Schemes/QuotientPairOpenFrames.lean` and `Schemes/QuotientPairScheme.lean`;
invariance under a common unit is `Schemes/ProjectiveLineCompatibility.lean`,
and the morphism attached to a quotient line sheaf, independent of the
frame cover, is `Schemes/QuotientLineSheafGlobal.lean`.
-/

@[expose] public section

noncomputable section

namespace FlagVarieties.Foundations.ProjectiveLine

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line `Proj R[X₀,X₁]`. -/
abbrev scheme : Scheme.{u} := Proj (grading R)


/-- The structure morphism to the coefficient-ring spectrum. -/
def toSpec : scheme R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (grading R) ≫ Spec.map (CommRingCat.ofHom (constants R))

variable {R} {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤)) (δ ε : Γ(X, ⊤))

/-- A framed unimodular quotient pair defines a scheme morphism. -/
def fromPair (h : IsCoprime δ ε) : X ⟶ scheme R :=
  Proj.fromOfGlobalSections (grading R) (evaluation φ δ ε)
    (map_irrelevant_eq_top φ δ ε h)


/-- The ordered-pair morphism lies over the given map on coefficients. -/
@[reassoc] theorem fromPair_toSpec (h : IsCoprime δ ε) :
    fromPair φ δ ε h ≫ toSpec R =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [toSpec, ← Category.assoc, fromPair,
    Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact evaluation_C φ δ ε r

end FlagVarieties.Foundations.ProjectiveLine
