module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.NormNum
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Closed finite-matrix rank conditions

The rank of a finite matrix is lower semicontinuous in its entries.
Consequently the condition that its rank is at most a given integer is closed.

## Main results

* `isOpen_setOf_rank_ge` gives openness of a lower bound on matrix rank.
* `isClosed_setOf_rank_le` gives closedness of an upper bound on matrix rank.
-/

@[expose] public section

namespace Matrix

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜] {m : Type v} {n : Type w}
  [Fintype m] [Fintype n] [DecidableEq n]

/-- A finite matrix having rank at least a fixed integer is an open condition. -/
theorem isOpen_setOf_rank_ge (k : ℕ) : IsOpen {A : Matrix m n 𝕜 | k ≤ A.rank} := by
  let φ : Matrix m n 𝕜 ≃ₗ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hφ : Continuous φ := φ.toContinuousLinearEquiv.continuous
  have hrank (A : Matrix m n 𝕜) :
      (φ A : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank = (A.rank : Cardinal) := by
    change Module.rank 𝕜 (LinearMap.range (Matrix.toEuclideanLin A)) = _
    rw [← Module.finrank_eq_rank]
    congr 1
    exact (A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun m 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  have heq : {A : Matrix m n 𝕜 | k ≤ A.rank} =
      φ ⁻¹' {f : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m |
        (k : Cardinal) ≤ (f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank} := by
    ext A
    change k ≤ A.rank ↔ (k : Cardinal) ≤
      (φ A : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank
    rw [hrank]
    norm_cast
  rw [heq]
  exact (_root_.isOpen_setOfPred_nat_le_rank k).preimage hφ

/-- A finite matrix having rank at most a fixed integer is a closed condition. -/
theorem isClosed_setOf_rank_le (k : ℕ) : IsClosed {A : Matrix m n 𝕜 | A.rank ≤ k} := by
  have heq : {A : Matrix m n 𝕜 | A.rank ≤ k} =
      {A : Matrix m n 𝕜 | k + 1 ≤ A.rank}ᶜ := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Nat.lt_succ_iff]
  rw [heq]
  exact (isOpen_setOf_rank_ge (𝕜 := 𝕜) (m := m) (n := n) (k + 1)).isClosed_compl

end Matrix
