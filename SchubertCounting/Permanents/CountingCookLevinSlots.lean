module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The exact finite box of tableau variables

Four tags distinguish states, choices, cells and heads. The remaining four digits use the emitted
tableau's time, state-or-tape, position and symbol radices, including every unused padding slot.
-/

@[expose] public section

namespace Permanents

/-- The full mixed-radix variable count, before unused variables are fixed by negative units. -/
def cookLevinVariableCount (states steps positions : ℕ) : ℕ :=
  4 * (steps + 1) * max states 3 * (positions + 2) * 4

/-- The five bounded coordinates of one variable in the emitted tableau box. -/
abbrev CookLevinSlot (states steps positions : ℕ) :=
  (((Fin 4 × Fin (steps + 1)) × Fin (max states 3)) × Fin (positions + 2)) × Fin 4

/-- Iterated finite-product encoding lists every flat slot exactly once. -/
def cookLevinSlotEquiv (states steps positions : ℕ) :
    CookLevinSlot states steps positions ≃ Fin (cookLevinVariableCount states steps positions) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (max states 3)))).trans
        finProdFinEquiv)
      (Equiv.refl (Fin (positions + 2)))).trans finProdFinEquiv)
    (Equiv.refl (Fin 4))).trans finProdFinEquiv

/-- The finite-box encoding uses the same most-significant-tag mixed-radix arithmetic. -/
theorem cookLevinSlotEquiv_val (states steps positions : ℕ)
    (slot : CookLevinSlot states steps positions) :
    (cookLevinSlotEquiv states steps positions slot).val =
      (((slot.1.1.1.1.val * (steps + 1) + slot.1.1.1.2.val) * max states 3 +
        slot.1.1.2.val) * (positions + 2) + slot.1.2.val) * 4 + slot.2.val := by
  change slot.2.val + 4 * (slot.1.2.val + (positions + 2) *
    (slot.1.1.2.val + max states 3 *
      (slot.1.1.1.2.val + (steps + 1) * slot.1.1.1.1.val))) = _
  ring

end Permanents
