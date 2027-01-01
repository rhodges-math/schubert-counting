module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.JacobsonSpace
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
public import Batteries.Tactic.SeqFocus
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
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-! # Constructible sets and closed points

In a Jacobson space every nonempty constructible set contains a closed point. Consequently,
closed points determine constructible subsets.

## Main results

* `GroupActions.constructible_closedPoint`: nonempty constructible sets contain closed points.
* `GroupActions.constructible_eq`: constructible sets with the same closed points are equal.
-/

@[expose] public section

open Set Topology

namespace GroupActions

variable {X : Type*} [TopologicalSpace X] [JacobsonSpace X]

/-- Every nonempty constructible subset of a Jacobson space contains a closed point. -/
theorem constructible_closedPoint {S : Set X} (hS : IsConstructible S) (hne : S.Nonempty) :
    (S ∩ closedPoints X).Nonempty := by
  induction S, hS using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun U hU V hV ↦ ⟨hU.1.union hV.1, hU.2.union hV.2⟩,
      fun U hU V hV ↦ ⟨hU.1.inter hV.1, hU.2.inter_isOpen hV.2 hV.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    exact nonempty_inter_closedPoints hne
      (hU.1.isLocallyClosed.inter hV.1.isClosed_compl.isLocallyClosed)
  | sup U _ V _ hU hV =>
    obtain hne | hne := Set.union_nonempty.mp hne
    · exact (hU hne).mono (Set.inter_subset_inter_left _ Set.subset_union_left)
    · exact (hV hne).mono (Set.inter_subset_inter_left _ Set.subset_union_right)

private theorem constructible_subset {S T : Set X} (hS : IsConstructible S)
    (hT : IsConstructible T) (hclosed : S ∩ closedPoints X ⊆ T) : S ⊆ T := by
  intro x hx
  by_contra hxt
  obtain ⟨p, hp, hpc⟩ := constructible_closedPoint (hS.sdiff hT) ⟨x, hx, hxt⟩
  exact hp.2 (hclosed ⟨hp.1, hpc⟩)

/-- Constructible subsets of a Jacobson space are determined by their closed points. -/
theorem constructible_eq {S T : Set X} (hS : IsConstructible S) (hT : IsConstructible T)
    (hclosed : S ∩ closedPoints X = T ∩ closedPoints X) : S = T := by
  apply Set.Subset.antisymm
  · apply constructible_subset hS hT
    rw [hclosed]
    exact Set.inter_subset_left
  · apply constructible_subset hT hS
    rw [← hclosed]
    exact Set.inter_subset_left

end GroupActions
