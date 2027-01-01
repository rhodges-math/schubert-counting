module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Finite clause incidences for the Valiant construction

Each literal occurrence records a variable, a clause and a sign. Selecting port one means that
the literal is true; the variable and clause factors express the consistency and satisfaction tests.
-/

@[expose] public section

noncomputable section

namespace Permanents

open Finset
open scoped Classical

/-- The finite variable, clause and sign data of a list of literal occurrences. -/
structure ClauseSystem (variableCount clauseCount occurrenceCount : ℕ) where
  /-- The variable read by each occurrence. -/
  var : Fin occurrenceCount → Fin variableCount
  /-- The clause containing each occurrence. -/
  clause : Fin occurrenceCount → Fin clauseCount
  /-- Positive literals have sign true and negative literals have sign false. -/
  sign : Fin occurrenceCount → Bool

/-- Port one denotes a true literal, and port zero denotes a false literal. -/
def truthPort (sign value : Bool) : Fin 2 := if value = sign then 1 else 0

namespace ClauseSystem

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Every clause has an occurrence whose variable value agrees with its literal sign. -/
def Satisfies (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (assignment : Fin variableCount → Bool) : Prop :=
  ∀ clause, ∃ occurrence, system.clause occurrence = clause ∧
    assignment (system.var occurrence) = system.sign occurrence

/-- The finite number of satisfying complete variable assignments, including unused variables. -/
def count (system : ClauseSystem variableCount clauseCount occurrenceCount) : ℕ :=
  Fintype.card {assignment : Fin variableCount → Bool // system.Satisfies assignment}

end ClauseSystem

end Permanents
