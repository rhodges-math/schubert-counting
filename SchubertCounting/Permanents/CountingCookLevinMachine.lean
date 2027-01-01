module

public import Complexitylib.Classes.P
public import Complexitylib.Models.TuringMachine.Deterministic
public import Complexitylib.SAT.CookLevin.Assembly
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
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Complexitylib.Classes.NP.Internal.Verifier.Linear
public import Complexitylib.Classes.P.DataEncode.Internal.Write
public import Complexitylib.Classes.P.Iterate.Internal
public import Complexitylib.Classes.P.NatCodes.Internal
public import Complexitylib.Classes.P.Range.Internal
public import Complexitylib.Classes.P.StringAccess.Internal
public import Complexitylib.Classes.P.Unary.Internal.Basic
public import Complexitylib.Classes.P.Unary.Internal.Bounded
public import Complexitylib.Classes.P.Unary.Internal.Log
public import Complexitylib.Models.TuringMachine.Hoare.Safety.Internal
public import Complexitylib.Models.TuringMachine.Subroutines.CopyOutput
public import Complexitylib.Models.TuringMachine.Witness.BoundSetup.Internal
public import Complexitylib.Models.TuringMachine.Witness.Internal
public import Complexitylib.Models.TuringMachine.Witness.Store.Internal
public import Complexitylib.Models.TuringMachine.Witness.Verifier.Internal
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Compiler.IR.CompilerM
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.ExtraModUses
public import Lean.Meta.CollectMVars
public import Lean.Meta.CompletionName
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Deterministic single-tape counting verifiers

Every polynomial-time verifier has a deterministic single-tape machine with one explicit polynomial
budget. Its padded all-false-choice trace decides the verifier and its tableau emitter is in FP.
-/

@[expose] public section

namespace Permanents

open Complexity

/-- A P verifier has a deterministic single-tape decider and the existing FP tableau emitter. -/
theorem exists_singleTape_verifier {verifier : Language} (hverifier : verifier ∈ P) :
    ∃ (machine : TM 1) (budget : Polynomial ℕ),
      machine.DecidesInTime verifier budget.eval ∧
        SAT.reductionFn machine.toNTM budget.eval ∈ FP := by
  obtain ⟨degree, hdegree⟩ := Set.mem_iUnion.mp hverifier
  obtain ⟨tapes, machine, time, hdecides, hpoly⟩ := hdegree
  obtain ⟨single, hsingle⟩ := machine.exists_singleTape_decidesInTime hdecides
  obtain ⟨budget, hbudget⟩ := (NTM.singleTapeSimTime_bigO (k := tapes) hpoly).pow_polynomial_bound
  exact ⟨single, budget, TM.DecidesInTime.mono hbudget hsingle,
    SAT.reductionFn_mem_FP single.toNTM budget⟩

/-- A deterministic verifier's padded all-false trace accepts exactly the verifier language. -/
theorem verifier_trace_accepts_iff (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (input : List Bool) :
    ((SAT.fcfg machine.toNTM input (fun _ => false) (budget.eval input.length)).state =
        machine.toNTM.qhalt ∧
      (SAT.fcfg machine.toNTM input (fun _ => false) (budget.eval input.length)).output.cells 1 =
        Γ.one) ↔ input ∈ verifier := by
  obtain ⟨final, elapsed, htime, hreach, hhalt, hyes, hno⟩ := hverifier input
  have htrace : SAT.fcfg machine.toNTM input (fun _ => false) (budget.eval input.length) =
      final := machine.toNTM_trace_of_reachesIn hreach hhalt htime (fun _ => false)
  rw [htrace]
  constructor
  · rintro ⟨_, houtput⟩
    by_contra hnot
    exact Γ.noConfusion (houtput.symm.trans (hno hnot))
  · intro hinput
    exact ⟨hhalt, hyes hinput⟩

end Permanents
