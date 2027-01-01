module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Finset.Powerset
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
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Connected unions of connected blocks in a graph quotient

The quotient graph has an edge only when an original graph edge
crosses two blocks. Connectivity of a collection of quotient vertices
therefore lifts to connectivity of the union of their original blocks.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups

variable {V I : Type*}
attribute [local instance] Classical.decEq

/-- Quotient adjacency is witnessed by a graph edge crossing
two blocks. The blocks need not be disjoint for this connectivity lemma. -/
def supportQuotientGraph (G : SimpleGraph V) (B : I → Set V) : SimpleGraph I :=
  SimpleGraph.fromRel (fun i j => ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- There exist elements satisfying

```lean
∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v
```
-/
theorem supportQuotientGraph_adj_crossing
    (G : SimpleGraph V) (B : I → Set V) {i j : I}
    (h : (supportQuotientGraph G B).Adj i j) :
    ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v := by
  rcases ((SimpleGraph.fromRel_adj _ i j).mp h).2 with h | h
  · exact h
  · obtain ⟨v, hv, u, hu, hvu⟩ := h
    exact ⟨u, hu, v, hv, hvu.symm⟩

/-- The union of blocks indexed by a finite set. -/
def supportBlockUnion (B : I → Set V) (S : Finset I) : Set V :=
  ⋃ i ∈ S, B i

/-- The equality is

```lean
supportBlockUnion B {i} = B i
```
-/
@[simp] theorem supportBlockUnion_singleton (B : I → Set V) (i : I) :
    supportBlockUnion B {i} = B i := by
  ext v
  simp [supportBlockUnion]

/-- The equality is

```lean
supportBlockUnion B (insert i S) = B i ∪ supportBlockUnion B S
```
-/
@[simp] theorem supportBlockUnion_insert (B : I → Set V) (S : Finset I) (i : I) :
    supportBlockUnion B (insert i S) = B i ∪ supportBlockUnion B S := by
  ext v
  simp [supportBlockUnion]

end ReductiveGroups
