module

public import SchubertCounting.Paper.CountingRankWalkData
public import Mathlib.Data.List.Sort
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
public import Batteries.Data.List.Perm
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Tactic.Ext
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.AppBuilder
public import Lean.Meta.CollectMVars
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar
import all Mathlib.Data.List.Sort

/-!
# Roots and edges in the two rank-fourteen traversals

The low codes are the root outputs. The other codes specify each edge together
with a direction, and every edge number occurs exactly once in each traversal.
-/

@[expose] public section

namespace Counting.RankExample

/-- The list of root output positions in a traversal code. -/
def walkRoots (walk : List ℕ) : List ℕ := walk.filter fun i => decide (i < 105)

/-- Read edge numbers in a traversal code by removing the orientation bit. -/
def walkEdges (walk : List ℕ) : List ℕ :=
  walk.filterMap fun i => if 105 ≤ i then some ((i - 105) / 2) else none

/-- The two traversals each choose 45 roots and list every one of the 367 edges once. -/
theorem walk_edge_counts :
    (walkRoots firstWalk).length = 45 ∧ (walkRoots secondWalk).length = 45 ∧
      (walkEdges firstWalk).insertionSort (· ≤ ·) = List.range 367 ∧
      (walkEdges secondWalk).insertionSort (· ≤ ·) = List.range 367 := by
  decide +kernel

end Counting.RankExample
