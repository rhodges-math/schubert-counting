module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic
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
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-! # Multiplicities on doubled paths

Each segment consists of two separately labelled edges. The target indegree two at an internal
vertex equates the forward counts of adjacent segments, leaving a binomial choice per segment.
-/

@[expose] public section

namespace Permanents

/-- The number of edges pointing forward in one doubled segment. -/
def forwardCount (directions : Bool × Bool) : ℕ :=
  directions.1.toNat + directions.2.toNat

/-- The labelled directions of a segment with a prescribed forward count. -/
abbrev ForwardPair (count : ℕ) := {directions : Bool × Bool // forwardCount directions = count}

/-- All segments of a doubled path have the same forward count. -/
abbrev DoubledPathPattern (segments count : ℕ) := Fin segments → ForwardPair count

/-- A segment with j forward edges has exactly choose(2,j) labelled orientations. -/
theorem card_forwardPair (count : ℕ) (hcount : count ≤ 2) :
    Fintype.card (ForwardPair count) = Nat.choose 2 count := by
  interval_cases count <;> decide

/-- The internal indegree equation forces adjacent segments to have the same forward count. -/
theorem doubledPath_internal_iff (previous next : Bool × Bool) :
    previous.1.toNat + previous.2.toNat + (!next.1).toNat + (!next.2).toNat = 2 ↔
      forwardCount previous = forwardCount next := by
  rcases previous with ⟨a, b⟩
  rcases next with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Permanents
