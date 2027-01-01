module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import Mathlib.GroupTheory.Solvable
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Forward.State.Initial
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.CollectMVars
public import Lean.Meta.CompletionName
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Dist
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.Commutator.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.QuotientGroup.Simple
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Group.Action.SemiconjBy
public import TauCeti.Algebra.Group.Pow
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
public import TauCeti.Data.Nat.Carry
public import TauCeti.Data.Nat.Choose.Basic
public import TauCeti.Data.Nat.Periodic.Basic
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
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.Localization.Pi
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.RingTheory.TensorProduct.Quotient
public import TauCeti.Topology.Homeomorph.SetCongr
import all TauCeti.Algebra.AlgebraicGroup.Solvable.Basic

/-!
# Borel Points Solvable

Geometric solvability of a fixed Borel quotient descends to its
ground-field-valued point group. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti CategoryTheory WithConv

universe u
variable {K : Type u} [Field K]

private theorem points_solvable_of_baseChangeIso
    (Q : CommHopfAlgCat K)
    (L : CommHopfAlgCat (AlgebraicClosure K))
    (e : L ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure K) Q)
    (hs : Group.IsSolvable
      (WithConv (L →ₐ[AlgebraicClosure K] AlgebraicClosure (AlgebraicClosure K)))) :
    Group.IsSolvable (WithConv (Q →ₐ[K] K)) := by
  let C := AlgebraicClosure K
  let D := AlgebraicClosure C
  let : Algebra K D := Algebra.compHom D (algebraMap K C)
  let : SMul K D := Algebra.toSMul
  let : IsScalarTower K C D := IsScalarTower.of_algebraMap_eq' rfl
  let E : WithConv (Q →ₐ[K] D) ≃* WithConv (L →ₐ[C] D) :=
    (AlgHom.baseChangePointsMulEquiv (k := K) (K := C) (A := Q) (R := D)).trans
      (BialgEquiv.mapDomainMulEquiv (A := D) (_root_.CommHopfAlgCat.ofIso e))
  have hsD : Group.IsSolvable (WithConv (Q →ₐ[K] D)) := by
    let : Group.IsSolvable (WithConv (L →ₐ[C] D)) := hs
    exact Group.isSolvable_of_isSolvable_injective
      (f := E.toMonoidHom) E.injective
  let : Group.IsSolvable (WithConv (Q →ₐ[K] D)) := hsD
  let f : K →ₐ[K] D := Algebra.ofId K D
  have hf : Function.Injective f := (algebraMap K D).injective
  exact Group.isSolvable_of_isSolvable_injective
    (f := AlgHom.mapValue (H := Q) f) (AlgHom.mapValue_injective hf)

private theorem borelQuotient_points_isSolvable_aux
    (H : CommHopfAlgCat K) [Algebra.FiniteType K H]
    (J : HopfIdeal K H) (hJ : HopfIdeal.IsBorel K H J) :
    Group.IsSolvable (WithConv ((CommHopfAlgCat.quotient H J) →ₐ[K] K)) := by
  let C := AlgebraicClosure K
  let H' := CommHopfAlgCat.baseChange (K := C) H
  let J' : HopfIdeal C H' := CommHopfAlgCat.baseChangeHopfIdeal (K := C) J
  let Q' := CommHopfAlgCat.quotient H' J'
  have hs0 := ((HopfIdeal.isBorel_iff K H J).mp hJ).2.2.1
  change Group.IsSolvable
    (WithConv (Q' →ₐ[C] AlgebraicClosure C)) at hs0
  let e : Q' ≅ CommHopfAlgCat.baseChange (K := C)
      (CommHopfAlgCat.quotient H J) :=
    CommHopfAlgCat.quotientBaseChangeIso (K := C) J
  exact points_solvable_of_baseChangeIso (CommHopfAlgCat.quotient H J) Q' e hs0

variable {B : Type u} [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B]


/-- The `K`-points of the original Borel quotient form a solvable group. -/
theorem borelQuotient_points_isSolvable (J : HopfIdeal K B)
    (hJ : HopfIdeal.IsBorel K (CommHopfAlgCat.of K B) J) :
    Group.IsSolvable (WithConv ((B ⧸ J.toIdeal) →ₐ[K] K)) := by
  exact borelQuotient_points_isSolvable_aux (CommHopfAlgCat.of K B) J hJ

end ReductiveGroups
