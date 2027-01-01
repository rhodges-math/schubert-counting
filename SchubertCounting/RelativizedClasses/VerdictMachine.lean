module

public import Complexitylib.Models.TuringMachine.Hoare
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
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# A single-bit output normalizer

The machine preserves a decider's verdict at output cell one and places a blank at cell two.
Rewinding to the left-end marker costs at most the original output-head position plus three steps.
-/

@[expose] public section

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- The rewind, skip-verdict, clear-terminator and halt phases of output normalization. -/
inductive VerdictPhase where
  | rewind | skip | clear | done
  deriving DecidableEq

/-- The output normalizer has four control states. -/
instance : Fintype VerdictPhase where
  elems := {.rewind, .skip, .clear, .done}
  complete := fun q => by cases q <;> simp

/-- Normalize a decision output to one bit without changing the verdict at cell one. -/
def verdictMachine (tapes : ℕ) : TM tapes where
  Q := VerdictPhase
  qstart := .rewind
  qhalt := .done
  δ := fun state input work output =>
    match state with
    | .rewind =>
        if output = Γ.start then
          (.skip, fun _ => .blank, .blank, idleDir input,
            fun i => idleDir (work i), .right)
        else
          (.rewind, fun _ => .blank, readBackWrite output, idleDir input,
            fun i => idleDir (work i), .left)
    | .skip =>
        (.clear, fun _ => .blank, readBackWrite output, idleDir input,
          fun i => idleDir (work i), .right)
    | .clear =>
        (.done, fun _ => .blank, .blank, idleDir input,
          fun i => idleDir (work i), idleDir output)
    | .done =>
        (.done, fun _ => .blank, .blank, idleDir input,
          fun i => idleDir (work i), idleDir output)
  δ_right_of_start := by
    intro state input work output
    cases state with
    | rewind =>
        dsimp only
        split
        · exact ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start, fun _ => rfl⟩
        · refine ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start, ?_⟩
          intro h
          contradiction
    | skip =>
        exact ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start, fun _ => rfl⟩
    | clear | done =>
        exact ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start,
          idleDir_right_of_start⟩

private theorem rewind_left {n : ℕ} (c : Cfg n (verdictMachine n).Q)
    (hs : c.state = .rewind) (hr : c.output.read ≠ Γ.start) :
    ∃ c', (verdictMachine n).step c = some c' ∧ c'.state = .rewind ∧
      c'.output.head = c.output.head - 1 ∧ c'.output.cells = c.output.cells := by
  let next : Cfg n (verdictMachine n).Q :=
    { state := .rewind
      input := c.input.move (idleDir c.input.read)
      work := fun i => (c.work i).writeAndMove .blank (idleDir (c.work i).read)
      output := c.output.move .left }
  refine ⟨next, ?_, rfl, ?_, rfl⟩
  · simp [TM.step, verdictMachine, hs, hr, next]
    exact writeAndMove_readBack c.output hr .left
  · rfl

private theorem rewind_start {n : ℕ} (c : Cfg n (verdictMachine n).Q)
    (hs : c.state = .rewind) (hr : c.output.read = Γ.start)
    (hns : ∀ j, 1 ≤ j → c.output.cells j ≠ Γ.start) :
    ∃ c', (verdictMachine n).step c = some c' ∧ c'.state = .skip ∧
      c'.output.head = 1 ∧ c'.output.cells = c.output.cells := by
  have hh : c.output.head = 0 := by
    by_contra h
    exact hns c.output.head (Nat.pos_of_ne_zero h) hr
  let next : Cfg n (verdictMachine n).Q :=
    { state := .skip
      input := c.input.move (idleDir c.input.read)
      work := fun i => (c.work i).writeAndMove .blank (idleDir (c.work i).read)
      output := c.output.move .right }
  refine ⟨next, ?_, rfl, ?_, rfl⟩
  · simp [TM.step, verdictMachine, hs, hr, Tape.writeAndMove, Tape.write, hh, next]
  · simp [next, Tape.move, hh]

/-- The normalizer produces exactly the original verdict bit in at most `bound + 3` steps. -/
theorem verdictMachine_hoareTime (n bound : ℕ) (bit : Bool) :
    (verdictMachine n).HoareTime
      (fun _ _ output => output.StartInvariant ∧ output.head ≤ bound ∧
        output.cells 1 = Γ.ofBool bit)
      (fun _ _ output => output.HasOutput [bit]) (bound + 3) := by
  intro input work output hpre
  obtain ⟨hinvariant, hhead, hbit⟩ := hpre
  let start : Cfg n (verdictMachine n).Q :=
    { state := .rewind, input := input, work := work, output := output }
  obtain ⟨atBit, hrewind, hstate, hatHead, hcells⟩ :=
    exists_reachesIn_of_rewindStep_output (verdictMachine n)
      (fun c hs hr _ _ => rewind_left c hs hr)
      (fun c hs hr _ hns => rewind_start c hs hr hns)
      output.head start rfl hinvariant.1 hinvariant.2 rfl
  have hread : atBit.output.read ≠ Γ.start := by
    rw [Tape.read, hatHead, hcells]
    exact hinvariant.2 1 (by omega)
  let atTerminator : Cfg n (verdictMachine n).Q :=
    { state := .clear
      input := atBit.input.move (idleDir atBit.input.read)
      work := fun i => (atBit.work i).writeAndMove .blank (idleDir (atBit.work i).read)
      output := atBit.output.move .right }
  have hskip : (verdictMachine n).step atBit = some atTerminator := by
    simp [TM.step, verdictMachine, hstate, atTerminator]
    exact writeAndMove_readBack atBit.output hread .right
  let final : Cfg n (verdictMachine n).Q :=
    { state := .done
      input := atTerminator.input.move (idleDir atTerminator.input.read)
      work := fun i => (atTerminator.work i).writeAndMove .blank
        (idleDir (atTerminator.work i).read)
      output := atTerminator.output.writeAndMove .blank (idleDir atTerminator.output.read) }
  have hclear : (verdictMachine n).step atTerminator = some final := by
    simp [TM.step, verdictMachine, atTerminator, final]
  have htermHead : atTerminator.output.head = 2 := by
    simp [atTerminator, Tape.move, hatHead]
  have hfinalCells : final.output.cells = Function.update atBit.output.cells 2 Γ.blank := by
    change (atTerminator.output.writeAndMove .blank _).cells = _
    simp only [Tape.writeAndMove, Tape.move_cells, Tape.write, htermHead,
      show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rfl
  refine ⟨final, output.head + 1 + 2, by omega, ?_, rfl, ?_⟩
  · exact reachesIn_trans _ hrewind (.step hskip (.step hclear .zero))
  · constructor
    · intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst i
      simpa [hfinalCells, hcells, start] using hbit
    · simp [hfinalCells]

end RelativizedClasses
