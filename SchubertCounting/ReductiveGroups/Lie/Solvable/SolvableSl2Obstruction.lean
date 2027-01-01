module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Solvable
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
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
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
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

/-!
# Solvable Sl 2 Obstruction

A solvable Lie algebra cannot contain an sl2 triple. This is
the obstruction needed to exclude opposing root spaces in a Borel tangent. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- Each member of an sl2 triple belongs to every derived-series term. -/
theorem sl2Triple_mem_derivedSeries {h e f : L} (ht : IsSl2Triple h e f) (n : ℕ) :
    h ∈ LieAlgebra.derivedSeries K L n ∧
    e ∈ LieAlgebra.derivedSeries K L n ∧
    f ∈ LieAlgebra.derivedSeries K L n := by
  induction n with
  | zero => exact ⟨LieSubmodule.mem_top _, LieSubmodule.mem_top _, LieSubmodule.mem_top _⟩
  | succ n ih =>
      have hb (x y : L) (hx : x ∈ LieAlgebra.derivedSeries K L n)
          (hy : y ∈ LieAlgebra.derivedSeries K L n) :
          ⁅x, y⁆ ∈ LieAlgebra.derivedSeries K L (n + 1) := by
        simpa only [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] using
          LieSubmodule.lie_mem_lie hx hy
      have hef := hb e f ih.2.1 ih.2.2
      have hhe := hb h e ih.1 ih.2.1
      have hhf := hb h f ih.1 ih.2.2
      refine ⟨?_, ?_, ?_⟩
      · simpa only [ht.lie_e_f] using hef
      · rw [ht.lie_h_e_smul K] at hhe
        have hz := (LieAlgebra.derivedSeries K L (n + 1)).smul_mem (2 : K)⁻¹ hhe
        simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0),
          one_smul, LieSubmodule.mem_toSubmodule] using hz
      · rw [ht.lie_lie_smul_f K] at hhf
        have hneg := (LieAlgebra.derivedSeries K L (n + 1)).neg_mem hhf
        rw [neg_neg] at hneg
        have hz := (LieAlgebra.derivedSeries K L (n + 1)).smul_mem (2 : K)⁻¹ hneg
        simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0),
          one_smul, LieSubmodule.mem_toSubmodule] using hz

include K in
/-- Nonzero sl2 triples obstruct solvability, in arbitrary dimension. -/
theorem not_isSolvable_of_sl2Triple {h e f : L} (ht : IsSl2Triple h e f) :
    ¬ LieAlgebra.IsSolvable L := by
  intro hs
  let _ := hs
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K L
  have hm := (sl2Triple_mem_derivedSeries (K := K) ht n).1
  rw [hn, LieSubmodule.mem_bot] at hm
  exact ht.h_ne_zero hm

end ReductiveGroups
