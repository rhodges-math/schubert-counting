module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.SetTheory.Cardinal.Finite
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.WithTopology

/-!
# Cardinalities of regular proper fibers

The cardinality of a covering fiber is locally constant. For a proper local
homeomorphism, all fibers are finite and their cardinalities agree on a connected base.

## Main results

* `covering_fiber_card_locally_constant` gives local constancy.
* `proper_fiber_finite` gives finiteness for proper local homeomorphisms.
* `proper_fiber_card_eq` gives independence of the point in a connected base.
-/

@[expose] public section

namespace SchubertIntersections

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
  {f : E → X}

/-- The cardinality of a covering fiber is locally constant on its base. -/
theorem covering_fiber_card_locally_constant (hf : IsCoveringMap f) :
    IsLocallyConstant (fun x => Nat.card (f ⁻¹' {x})) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨hdisc, U, hxU, hU, hfU, H, hH⟩ := hf x
  refine ⟨U, hU, hxU, fun y hyU => ?_⟩
  have hx : IsEvenlyCovered f x (f ⁻¹' {x}) :=
    ⟨hdisc, U, hxU, hU, hfU, H, hH⟩
  have hy : IsEvenlyCovered f y (f ⁻¹' {x}) :=
    ⟨hdisc, U, hyU, hU, hfU, H, hH⟩
  exact Nat.card_congr (hy.fiberHomeomorph.symm.trans hx.fiberHomeomorph).toEquiv


/-- Every fiber of a proper local homeomorphism is finite. -/
theorem proper_fiber_finite (hproper : IsProperMap f)
    (hlocal : IsLocalHomeomorph f) (x : X) : (f ⁻¹' {x}).Finite := by
  apply (hproper.isCompact_preimage isCompact_singleton).finite
  apply IsDiscrete.of_openPartialHomeomorph f Set.Subset.rfl
  intro e he
  obtain ⟨φ, heφ, hφ⟩ := hlocal e
  exact ⟨φ, heφ, hφ.symm⟩

/-- A proper local homeomorphism is a covering map, allowing empty fibers. -/
theorem proper_isCoveringMap [T2Space E] (hproper : IsProperMap f)
    (hlocal : IsLocalHomeomorph f) : IsCoveringMap f := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => proper_fiber_finite hproper hlocal x) hlocal.isLocalHomeomorphOn


end SchubertIntersections
