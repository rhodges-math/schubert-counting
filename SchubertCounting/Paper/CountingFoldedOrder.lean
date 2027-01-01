module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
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
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # Finding the stretch generator by counting roots -/

@[expose] public section

namespace Counting

open Polynomial

variable {K : Type*} [Field K] [Finite K]

private theorem foldedScalarOrder_pos {x : K} (hx : x ≠ 0) : 0 < orderOf x := by
  let u := Units.mk0 x hx
  change 0 < orderOf (u : K)
  rw [orderOf_units]
  exact orderOf_pos u

/-- A nonzero candidate passes the order test exactly when none of the tested powers is one. -/
theorem foldedOrder_test {x : K} (hx : x ≠ 0) (m : ℕ) :
    m < orderOf x ↔ ∀ j : Fin m, x ^ (j.val + 1) ≠ 1 := by
  constructor
  · intro h j he
    have hh := Nat.le_of_dvd (Nat.succ_pos j.val) (orderOf_dvd_of_pow_eq_one he)
    omega
  · intro h
    by_contra! hm
    have hPos := foldedScalarOrder_pos hx
    let j : Fin m := ⟨orderOf x - 1, by omega⟩
    apply h j
    have he : j.val + 1 = orderOf x := by change orderOf x - 1 + 1 = orderOf x; omega
    rw [he, pow_orderOf_eq_one]

/-- Every set of more than m squared distinct nonzero candidates contains a stretch generator. -/
theorem exists_foldedOrder_of_large_trials (m : ℕ) (T : Finset K) (hT : m * m < T.card)
    (h0 : (0 : K) ∉ T) : ∃ x ∈ T, m < orderOf x := by
  classical
  let P (i : ℕ) : K[X] := X ^ (i + 1) - C 1
  let S := (Finset.range m).biUnion fun i => (P i).roots.toFinset
  have hn (i : ℕ) : P i ≠ 0 := by
    have hd : (P i).natDegree = i + 1 := natDegree_X_pow_sub_C _
    intro hz
    rw [hz, natDegree_zero] at hd
    omega
  have hCard : S.card ≤ m * m := by
    simpa only [S, Finset.card_range] using
      Finset.card_biUnion_le_card_mul (Finset.range m) (fun i => (P i).roots.toFinset) m
        (fun i hi => ((Multiset.toFinset_card_le _).trans
          (card_roots_X_pow_sub_C (Nat.succ_pos i) (1 : K))).trans
            (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  by_contra! h
  have hSub : T ⊆ S := by
    intro x hx
    have hx0 : x ≠ 0 := fun he => h0 (he ▸ hx)
    have hxPos := foldedScalarOrder_pos hx0
    have hxBound := h x hx
    let j := orderOf x - 1
    have hj : j < m := by dsimp [j]; omega
    have he : j + 1 = orderOf x := by dsimp [j]; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr hj, Multiset.mem_toFinset.mpr ((mem_roots (hn j)).mpr ?_)⟩
    simp [IsRoot, P, he, pow_orderOf_eq_one]
  exact (Nat.not_le_of_lt hT) ((Finset.card_le_card hSub).trans hCard)

end Counting
