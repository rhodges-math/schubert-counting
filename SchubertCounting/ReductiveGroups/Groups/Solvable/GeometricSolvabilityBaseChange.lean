module

public import SchubertCounting.ReductiveGroups.Groups.Solvable.DerivedGroupWordIdentity
public import SchubertCounting.ReductiveGroups.Groups.Solvable.DerivedWordClosure
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.Data.Nat.Dist
public import Mathlib.GroupTheory.Commutator.Finite
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.QuotientGroup.Simple
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Qify
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Group.Action.SemiconjBy
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.Algebra.GroupWithZero.Pi
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Data.Fin.PartialProd
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Data.List.TakeDrop
public import TauCeti.Data.List.Zip
public import TauCeti.Data.Multiset.Fintype
public import TauCeti.Data.Multiset.Replicate
public import TauCeti.Data.Nat.Choose.Basic
public import TauCeti.Data.Nat.Pow
public import TauCeti.GroupTheory.GroupAction.Closure
public import TauCeti.GroupTheory.GroupAction.Orbit.Basic
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.GroupTheory.Index.Two
public import TauCeti.GroupTheory.Perm.Cycle.Colouring
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.GroupTheory.Perm.ProdCongr
public import TauCeti.GroupTheory.QuotientGroup.Index
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Order.MinMax
public import TauCeti.RingTheory.Flat.Descent
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Localization.Pi
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
import all TauCeti.Algebra.AlgebraicGroup.Solvable.Basic

/-!
# Geometric Solvability Base Change

Over an algebraically closed field, a reduced finite-type group's
rational solvability implies solvability over every value algebra and hence
geometric solvability after extension of the base field. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open TauCeti WithConv

universe u
variable {K B : Type u} [Field K] [IsAlgClosed K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [IsReduced B]

/-- For these parameters,

```lean
Group.IsSolvable (WithConv (B →ₐ[K] A))
```
-/
theorem affineGroupPoints_isSolvable_of_rational
    (h : Group.IsSolvable (WithConv (B →ₐ[K] K)))
    {A : Type*} [CommRing A] [Algebra K A] :
    Group.IsSolvable (WithConv (B →ₐ[K] A)) := by
  let := h
  obtain ⟨n, hn⟩ := DerivedWordSolvability.exists_identity_of_isSolvable
    (G := WithConv (B →ₐ[K] K))
  exact isSolvable_of_derivedGroupWord_identity n
    (derivedGroupWord_eq_one_of_rational n hn)

/-- The equality is

```lean
geometricallySolvablePointsCommHopfAlgProperty L
      (CommHopfAlgCat.baseChange (K := L) H)
```
-/
theorem GeometricallySolvable.baseChange_of_reduced
    (H : CommHopfAlgCat.{u} K) [Algebra.FiniteType K H] [IsReduced H]
    (hH : geometricallySolvablePointsCommHopfAlgProperty K H)
    (L : Type u) [Field L] [Algebra K L] :
    geometricallySolvablePointsCommHopfAlgProperty L
      (CommHopfAlgCat.baseChange (K := L) H) := by
  let : Group.IsSolvable (WithConv (H →ₐ[K] AlgebraicClosure K)) := hH
  have hrat : Group.IsSolvable (WithConv (H →ₐ[K] K)) :=
    Group.isSolvable_of_isSolvable_injective
      (f := AlgHom.mapValue (H := H) (Algebra.ofId K (AlgebraicClosure K)))
      (AlgHom.mapValue_injective (algebraMap K (AlgebraicClosure K)).injective)
  let A := AlgebraicClosure L
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  let : SMul K A := Algebra.toSMul
  let : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq' rfl
  let : Group.IsSolvable (WithConv (H →ₐ[K] A)) :=
    affineGroupPoints_isSolvable_of_rational hrat
  let e := AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := A)
  exact Group.isSolvable_of_isSolvable_injective
    (f := e.symm.toMonoidHom) e.symm.injective

end ReductiveGroups
