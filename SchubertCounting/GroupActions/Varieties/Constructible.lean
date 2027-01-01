module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Irreducible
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

/-! # Dense constructible sets

A dense constructible subset of a nonempty topological space contains a nonempty open
subset. This is the topological step that supplies an open subset in the closure of an
algebraic group orbit.

## Main results

* `GroupActions.exists_open_subset`: dense constructible sets contain nonempty open subsets.

## References

* M. Brion, *Introduction to actions of algebraic groups*, Luminy lecture notes (2009),
  Proposition 1.11.
-/

@[expose] public section

open Set Topology

namespace GroupActions

variable {X : Type*} [TopologicalSpace X]

private theorem open_subset_or_compl {S : Set X} (hS : IsConstructible S) :
    ∀ W : Set X, IsOpen W → W.Nonempty →
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ (U ⊆ S ∨ U ⊆ Sᶜ) := by
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact V hV _ =>
    intro W hW hWne
    by_cases hne : (W ∩ V).Nonempty
    · exact ⟨W ∩ V, hW.inter hV, hne, inter_subset_left, Or.inl inter_subset_right⟩
    · refine ⟨W, hW, hWne, Set.Subset.rfl, Or.inr ?_⟩
      intro x hxW hxV
      exact hne ⟨x, hxW, hxV⟩
  | union S _ T _ hS hT =>
    intro W hW hWne
    obtain ⟨U, hU, hUne, hUW, hUS | hUS⟩ := hS W hW hWne
    · exact ⟨U, hU, hUne, hUW, Or.inl (hUS.trans Set.subset_union_left)⟩
    obtain ⟨V, hV, hVne, hVU, hVT | hVT⟩ := hT U hU hUne
    · exact ⟨V, hV, hVne, hVU.trans hUW, Or.inl (hVT.trans Set.subset_union_right)⟩
    refine ⟨V, hV, hVne, hVU.trans hUW, Or.inr ?_⟩
    intro x hx hmem
    exact hmem.elim (hUS (hVU hx)) (hVT hx)
  | compl S _ hS =>
    intro W hW hWne
    obtain ⟨U, hU, hUne, hUW, hUS | hUS⟩ := hS W hW hWne
    · exact ⟨U, hU, hUne, hUW, Or.inr (by simpa only [compl_compl] using hUS)⟩
    · exact ⟨U, hU, hUne, hUW, Or.inl hUS⟩

/-- A dense constructible set in a nonempty space contains a nonempty open subset. -/
theorem exists_open_subset [Nonempty X] {S : Set X}
    (hS : IsConstructible S) (hdense : Dense S) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ S := by
  obtain ⟨U, hU, hne, -, hUS | hUS⟩ :=
    open_subset_or_compl hS Set.univ isOpen_univ Set.univ_nonempty
  · exact ⟨U, hU, hne, hUS⟩
  · obtain ⟨x, hxS, hxU⟩ := hdense.exists_mem_open hU hne
    exact (hUS hxU hxS).elim

end GroupActions
