module

public import SchubertCounting.GroupActions.Varieties.FiniteDimension
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import Mathlib.Algebra.Algebra.Subalgebra.Rank
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.FieldTheory.MvRatFunc.Rank
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.GroupTheory.MonoidLocalization.Cardinality
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
public import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Field.Subfield.Basic
public import TauCeti.Algebra.MvPolynomial.Eval
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import TauCeti.Data.Set.Lattice
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.FieldTheory.Minpoly.Lifts
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.RingTheory.FiniteType.ULift
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Polynomial.FiniteDescent
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Sober

/-! # Dimension and rational functions

The natural dimension of an irreducible variety equals the finite transcendence degree of
its function field over the base field.

## Main results

* `GroupActions.Variety.natDim_functionField`: dimension equals function-field transcendence
  degree, with the base algebra structure induced by the variety's structure morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

namespace GroupActions.Variety

universe u

variable {K : Type u} [Field K] (X : GroupActions.Variety K) [IrreducibleSpace X.scheme]

/-- The natural dimension equals the finite transcendence degree of the function field. -/
theorem natDim_functionField :
    letI : X.scheme.Over (Spec (.of K)) := ⟨X.toSpec⟩
    letI : IsIntegral X.scheme := isIntegral_of_irreducibleSpace_of_isReduced X.scheme
    X.natDim = (Algebra.trdeg K X.scheme.functionField).toNat := by
  let : X.scheme.Over (Spec (.of K)) := ⟨X.toSpec⟩
  let : IsIntegral X.scheme := isIntegral_of_irreducibleSpace_of_isReduced X.scheme
  have : LocallyOfFiniteType (X.scheme ↘ Spec (.of K)) := X.locallyOfFiniteType
  have hdim :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
      (X := X.scheme)
  change X.dim = _ at hdim
  rw [← X.natDim_cast] at hdim
  exact ENat.natCast_inj.mp (WithBot.coe_inj.mp hdim)

end GroupActions.Variety
