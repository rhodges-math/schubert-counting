module

public import Complexitylib.SAT.CookLevin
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
# Exact assignment transport along flat-variable renaming

An assignment is transported by listing the images of its true variables. Injectivity makes every
renamed read agree, including false default reads outside the original finite assignment.
-/

@[expose] public section

namespace Permanents

open Complexity.SAT

/-- Push the finite set of true variables through a variable-index map. -/
def pushAssignment (rename : ℕ → ℕ) (assignment : Assignment) : Assignment :=
  listAssign (((List.range assignment.length).filter (fun i => assignment.get i)).map rename)

/-- Injective renaming preserves every assignment read, including the false tail. -/
theorem pushAssignment_get {rename : ℕ → ℕ} (hinj : Function.Injective rename)
    (assignment : Assignment) (index : ℕ) :
    (pushAssignment rename assignment).get (rename index) = assignment.get index := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro htrue
    have hmem := listAssign_mem_of_get htrue
    obtain ⟨source, hsource, heq⟩ := List.mem_map.mp hmem
    have hsame := hinj heq
    subst source
    exact (List.mem_filter.mp hsource).2
  · intro htrue
    have hindex : index < assignment.length := by
      by_contra hnot
      have hfalse := Assignment.get_of_length_le (α := assignment) (v := index)
        (Nat.le_of_not_gt hnot)
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    exact listAssign_get_true (List.mem_map.mpr ⟨index,
      List.mem_filter.mpr ⟨List.mem_range.mpr hindex, htrue⟩, rfl⟩)

/-- Exact assignment transport preserves the evaluation of every renamed formula. -/
theorem eval_pushAssignment {rename : ℕ → ℕ} (hinj : Function.Injective rename)
    (assignment : Assignment) (formula : CNF) :
    CNF.eval (pushAssignment rename assignment) (CNF.mapVar rename formula) =
      CNF.eval assignment formula :=
  CNF.eval_mapVar_eq _ _ _ _ (fun _ _ _ _ => pushAssignment_get hinj assignment _)

/-- Lifting a flat assignment evaluates exactly the existing computation tableau. -/
theorem tableauCNF_eval_push (N : Complexity.NTM 1) (steps : ℕ) (input : List Bool)
    (assignment : Assignment) :
    CNF.eval (pushAssignment (Tableau.encOf N steps (steps + input.length + 1)) assignment)
      (tableauCNF N steps input) = CNF.eval assignment (tableauCNFFlat N steps input) := by
  rw [← tableauCNFFlat_mapVar]
  exact eval_pushAssignment (Tableau.encOf_injective N steps _) assignment _

end Permanents
