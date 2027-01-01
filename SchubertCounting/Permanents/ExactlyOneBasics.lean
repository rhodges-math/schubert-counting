module

public import Mathlib.Data.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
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
public import Lean.Elab.Term.TermElabM
public import Lean.Exception
public import Lean.Meta.AppBuilder
public import Lean.Meta.Hint
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.SynthInstance
public import Lean.Parser.Module.Syntax
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-! # Exactly-one truth constraints -/

@[expose] public section

namespace Permanents

/-- The number of true entries of a list of literal values. -/
def truthSum (values : List Bool) : ℕ := (values.map Bool.toNat).sum

/-- Exactly one literal occurrence is true. -/
def ExactlyOne (values : List Bool) : Prop := truthSum values = 1

end Permanents
