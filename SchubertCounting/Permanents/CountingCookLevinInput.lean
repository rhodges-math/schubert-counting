module

public import SchubertCounting.Permanents.CountingCookLevinPadding
public import Complexitylib.SAT.CookLevin
public import Batteries.Data.List.Count
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.CompletionName
public import Lean.Meta.Tactic.Simp.Rewrite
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
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Fintype.Order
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
# Free fixed-length witness cells in the initial configuration

Only the witness segment of the input tape is left free, with each cell restricted to zero or one.
All other start clauses and all seven computation families keep their existing flat tableau indices.
-/

@[expose] public section

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The witness input-tape cells, with tape position zero reserved for the start marker. -/
def witnessInputPosition (prefixLength width tape position : ℕ) : Prop :=
  tape = 0 ∧ prefixLength < position ∧ position ≤ prefixLength + width

/-- The witness-cell mask is decided by three natural comparisons. -/
instance (prefixLength width tape position : ℕ) :
    Decidable (witnessInputPosition prefixLength width tape position) := by
  unfold witnessInputPosition
  infer_instance

/-- A witness start cell permits zero or one; every other cell has its template symbol. -/
def freeInputClauseF (states steps positions : ℕ) (fixedPrefix : List Bool)
    (width tape position : ℕ) : Clause :=
  if witnessInputPosition fixedPrefix.length width tape position then
    [⟨true, vCellF states steps positions 0 tape position (symIdx Γ.zero)⟩,
      ⟨true, vCellF states steps positions 0 tape position (symIdx Γ.one)⟩]
  else [⟨true, vCellF states steps positions 0 tape position
    (symIdx (initCellSym (fixedPrefix ++ List.replicate width false) tape position))⟩]

/-- Start clauses with the declared witness cells free and restricted to Boolean symbols. -/
def freeStartClausesF (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ) : CNF :=
  let template := fixedPrefix ++ List.replicate width false
  let positions := steps + template.length + 1
  let states := Fintype.card N.Q
  ([⟨true, vStateF states steps positions 0 (stateIdx N N.qstart)⟩] : Clause) ::
    ((List.range 3).map (fun tape => ([⟨true, vHeadF states steps positions 0 tape 0⟩] : Clause)) ++
      (List.range 3).flatMap (fun tape => (List.range (positions + 1)).map fun position =>
        freeInputClauseF states steps positions fixedPrefix width tape position))

/-- The emitted tableau with free witness start cells and all canonical padding units. -/
def freeTableauCNF (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ) : CNF :=
  let template := fixedPrefix ++ List.replicate width false
  let positions := steps + template.length + 1
  let states := Fintype.card N.Q
  oneHotStatesF N steps positions ++ oneHotCellsF states steps positions ++
    oneHotHeadsF states steps positions ++ freeStartClausesF N steps fixedPrefix width ++
    frameClausesF states steps positions ++ activeTransitionClausesF N steps positions ++
    acceptClausesF N steps positions ++ cookLevinPaddingCNF states steps positions

end Permanents
