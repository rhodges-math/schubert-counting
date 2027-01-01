module

public import SchubertCounting.Permanents.CountingCookLevinSlots
public import Complexitylib.SAT.CookLevin
public import Batteries.Data.List.Count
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
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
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
# Exact finite bounds for emitted tableau atoms

The finite slot encoding agrees with the existing mixed-radix emitter. States, choices, cells and
heads therefore lie in one fixed polynomial-size variable box, without changing their indices.
-/

@[expose] public section

namespace Permanents

open Complexity.SAT

/-- The finite slot index is exactly the flat variable used by the Cook-Levin emitter. -/
theorem cookLevinSlotEquiv_flat (states steps positions : ℕ)
    (slot : CookLevinSlot states steps positions) :
    (cookLevinSlotEquiv states steps positions slot).val =
      Tableau.flatVar (steps + 1) (max states 3) (positions + 2) 4
        slot.1.1.1.1.val slot.1.1.1.2.val slot.1.1.2.val slot.1.2.val slot.2.val :=
  cookLevinSlotEquiv_val states steps positions slot

/-- The finite slot's injective renaming is its original tagged tableau atom. -/
theorem cookLevinSlot_encOf (N : Complexity.NTM 1) (steps positions : ℕ)
    (slot : CookLevinSlot (Fintype.card N.Q) steps positions) :
    Tableau.encOf N steps positions (cookLevinSlotEquiv _ _ _ slot).val =
      if slot.1.1.1.1.val = 2 then
        Tableau.enc 2 slot.1.1.1.2.val slot.1.1.2.val (Nat.pair slot.1.2.val slot.2.val) 0
      else Tableau.enc slot.1.1.1.1.val slot.1.1.1.2.val slot.1.1.2.val
        slot.1.2.val slot.2.val := by
  rw [Tableau.encOf, cookLevinSlotEquiv_flat, Tableau.flatToEnc]
  obtain ⟨hsymbol, hposition, htape, htime, htag⟩ := Tableau.flatVar_decode
    slot.1.1.1.2.isLt slot.1.1.2.isLt slot.1.2.isLt slot.2.isLt
  rw [hsymbol, hposition, htape, htime, htag]

/-- Distinct symbol digits at one fixed cell have distinct flat variable indices. -/
theorem flatCell_symbol_injective (states steps positions time tape position : ℕ) :
    Function.Injective (Tableau.vCellF states steps positions time tape position) := by
  intro first second h
  exact Nat.add_left_cancel h

end Permanents
