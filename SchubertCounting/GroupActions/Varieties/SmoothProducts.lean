module

public import SchubertCounting.GroupActions.Varieties.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.SModEq.Pointwise
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Extension.Cotangent.Free
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.Unramified.Pi
public import TauCeti.RingTheory.Ideal.MinimalPrime.Basic

/-! # Products with a smooth variety

The product of a smooth variety with a reduced variety is reduced. Smoothness gives flat,
geometrically reduced fibres, and the second factor is locally Noetherian.

## Main definitions

* `GroupActions.Variety.smoothProductVariety`: the product variety with a smooth first factor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace GroupActions.Variety

noncomputable section

universe u

variable {K : Type u} [Field K]

/-- The product with a smooth first factor is reduced and of finite type. -/
abbrev smoothProductVariety (A B : GroupActions.Variety K) [Smooth A.toSpec] :
    GroupActions.Variety K where
  scheme := (A.toOver ⊗ B.toOver).left
  toSpec := (A.toOver ⊗ B.toOver).hom
  reduced := by
    change IsReduced (Limits.pullback A.toSpec B.toSpec)
    infer_instance
  separated := by
    change IsSeparated (Limits.pullback.fst A.toSpec B.toSpec ≫ A.toSpec)
    infer_instance
  locallyOfFiniteType := by
    change LocallyOfFiniteType (Limits.pullback.fst A.toSpec B.toSpec ≫ A.toSpec)
    infer_instance
  quasiCompact := by
    change QuasiCompact (Limits.pullback.fst A.toSpec B.toSpec ≫ A.toSpec)
    infer_instance

end

end GroupActions.Variety
