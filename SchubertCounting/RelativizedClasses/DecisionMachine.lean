module

public import SchubertCounting.RelativizedClasses.VerdictMachine
public import Complexitylib.Classes.P
public import Batteries.Data.List.Count
public import Complexitylib.Classes.P.DataEncode.Internal.Write
public import Complexitylib.Classes.P.Iterate.Internal
public import Complexitylib.Classes.P.NatCodes.Internal
public import Complexitylib.Classes.P.Range.Internal
public import Complexitylib.Classes.P.StringAccess.Internal
public import Complexitylib.Classes.P.Unary.Internal.Basic
public import Complexitylib.Classes.P.Unary.Internal.Bounded
public import Complexitylib.Classes.P.Unary.Internal.Log
public import Complexitylib.Models.TuringMachine.Registers.Horner
public import Complexitylib.Models.TuringMachine.Registers.InputLen
public import Complexitylib.Models.TuringMachine.Subroutines.CopyOutput
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.CompletionName
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Transform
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
public import Mathlib.Data.List.Enum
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
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# From deterministic decision to a Boolean function

A deterministic decider followed by output normalization computes its characteristic bit.
The conversion preserves the work-tape bank and at most doubles the transition bound.
-/

@[expose] public section

noncomputable section

namespace RelativizedClasses

open Complexity
open Complexity.TM
open scoped Classical

/-- Run a deterministic decider and terminate its output immediately after the verdict bit. -/
def decisionFlagMachine {n : ℕ} (machine : TM n) : TM n :=
  seqTM machine (verdictMachine n)

/-- The normalized decider computes its characteristic bit within twice its time plus five. -/
theorem decisionFlagMachine_computes {n : ℕ} (machine : TM n) {language : Language}
    {time : ℕ → ℕ} (hdecides : machine.DecidesInTime language time) :
    (decisionFlagMachine machine).ComputesInTime (fun x => [decide (x ∈ language)])
      (fun m => 2 * time m + 5) := by
  intro x
  let pre : Complexity.TapePred n := fun input work output =>
    input = Tape.init (x.map Γ.ofBool) ∧ work = (fun _ => Tape.init []) ∧
      output = Tape.init []
  let mid : Complexity.TapePred n := fun _ _ output => output.StartInvariant ∧
    output.head ≤ time x.length ∧ output.cells 1 = Γ.ofBool (decide (x ∈ language))
  have hfirst : machine.HoareTime pre mid (time x.length) := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    obtain ⟨final, steps, hsteps, hreach, hhalt, haccept, hreject⟩ := hdecides x
    refine ⟨final, steps, hsteps, hreach, hhalt, ?_, ?_, ?_⟩
    · exact ⟨output_cells_zero_eq_start_of_reachesIn hreach rfl,
        output_cells_ne_start_of_reachesIn hreach Tape.init_nil_cells_ne_start⟩
    · have hhead := machine.output_head_reachesIn_bound hreach
      have hsmall : final.output.head ≤ steps := by
        simpa only [TM.initCfg, Cfg.init, Tape.init_head, zero_add] using hhead
      exact hsmall.trans hsteps
    · by_cases hx : x ∈ language
      · simpa [hx, Γ.ofBool] using haccept hx
      · simpa [hx, Γ.ofBool] using hreject hx
  have htransition : ∀ input work output, mid input work output →
      (transitionTape output).StartInvariant ∧
        (transitionTape output).head ≤ time x.length + 1 ∧
        (transitionTape output).cells 1 = Γ.ofBool (decide (x ∈ language)) := by
    rintro input work output ⟨hinvariant, hhead, hbit⟩
    have hcells := transitionTape_cells output hinvariant.2
    refine ⟨?_, head_transitionTape_le hinvariant.1 hhead, ?_⟩
    · simpa only [Tape.StartInvariant, hcells] using hinvariant
    · simpa only [hcells] using hbit
  have hcombined := seqTM_hoareTime machine (verdictMachine n) hfirst htransition
    (verdictMachine_hoareTime n (time x.length + 1) (decide (x ∈ language)))
  obtain ⟨final, steps, hsteps, hreach, hhalt, hout⟩ :=
    hcombined (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init [])
      ⟨rfl, rfl, rfl⟩
  refine ⟨final, steps, ?_, hreach, hhalt, hout⟩
  change steps ≤ time x.length + 1 + (time x.length + 1 + 3) at hsteps
  change steps ≤ 2 * time x.length + 5
  omega

end RelativizedClasses
