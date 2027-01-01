module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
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
public import Batteries.Data.List.Pairwise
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
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-! # Permanents and zero-one perfect matchings

The permanent is the sum of the weights of all permutation matchings. For a zero-one
matrix, it counts the permutations supported on its true entries.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Permanents

/-- The permanent of a finite square matrix over a commutative semiring. -/
abbrev permanent {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) : R := Matrix.permanent A

/-- The row-indexed permutation formula for the permanent. -/
theorem permanent_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) :
    permanent A = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
  simpa only [Matrix.permanent, Matrix.transpose_apply] using
    (Matrix.permanent_transpose A).symm

/-- The permanent of a zero-one matrix, with Boolean true interpreted as one. -/
def permanent01 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι Bool) : ℕ :=
  permanent (fun i j => if A i j then 1 else 0 : Matrix ι ι ℕ)

/-- A perfect matching is a permutation all of whose selected entries are true. -/
abbrev PerfectMatching {ι : Type*} (A : Matrix ι ι Bool) :=
  {σ : Equiv.Perm ι // ∀ i, A i (σ i) = true}

/-- A zero-one permanent is the cardinality of its finite perfect-matching type. -/
theorem permanent01_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Bool) : permanent01 A = Fintype.card (PerfectMatching A) := by
  classical
  change permanent (fun i j : ι => if A i j then (1 : ℕ) else 0) = _
  rw [permanent_eq_sum (fun i j : ι => if A i j then (1 : ℕ) else 0)]
  simp only [Fintype.prod_boole]
  rw [Fintype.card_subtype]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]

end Permanents
