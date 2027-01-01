module

public import Mathlib.Algebra.Lie.Derivation.Killing
public import Mathlib.LinearAlgebra.BilinearForm.Properties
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
public import Mathlib.Algebra.DirectSum.LinearMap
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
public import Mathlib.LinearAlgebra.PID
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
# Killing Cocycle

Scalar two-cocycles on a finite-dimensional Killing Lie algebra are coboundaries. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
  [FiniteDimensional K S] [LieAlgebra.IsKilling K S]

/-- An alternating scalar-valued Lie two-cocycle on a Killing Lie algebra is evaluation of a
linear functional on the Lie bracket. -/
theorem killing_cocycle_is_coboundary
    (ω : S →ₗ[K] S →ₗ[K] K)
    (hAlt : ∀ x : S, ω x x = 0)
    (hCocycle : ∀ x y z : S,
      ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0) :
    ∃ f : S →ₗ[K] K, ∀ x y : S, ω x y = f ⁅x, y⁆ := by
  let κ := killingForm K S
  let e := κ.toDual (LieAlgebra.IsKilling.killingForm_nondegenerate K S)
  let Dlin : S →ₗ[K] S := e.symm.toLinearMap.comp ω
  have hD (x y : S) : κ (Dlin x) y = ω x y := by
    exact LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := LieAlgebra.IsKilling.killingForm_nondegenerate K S) (ω x) y
  have hskew (x y : S) : ω x y = -ω y x := by
    have h := hAlt (x + y)
    simp only [map_add, LinearMap.add_apply, hAlt x, hAlt y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  let D : LieDerivation K S S := {
    toLinearMap := Dlin
    leibniz' := by
      intro x y
      apply e.injective
      ext z
      change κ (Dlin ⁅x, y⁆) z = κ (⁅x, Dlin y⁆ - ⁅y, Dlin x⁆) z
      have hinv (a b c : S) : κ ⁅a, b⁆ c = -κ b ⁅a, c⁆ :=
        LieModule.traceForm_apply_lie_apply' K S S a b c
      have h₁ : κ ⁅x, Dlin y⁆ z = ω y ⁅z, x⁆ := by
        rw [hinv]
        rw [← lie_skew z x, map_neg, hD]
      have h₂ : κ ⁅y, Dlin x⁆ z = -ω x ⁅y, z⁆ := by
        rw [hinv, hD]
      have hω : ω ⁅x, y⁆ z = ω x ⁅y, z⁆ + ω y ⁅z, x⁆ := by
        rw [hskew x ⁅y, z⁆, hskew y ⁅z, x⁆]
        linear_combination hCocycle x y z
      rw [hD, hω, map_sub, LinearMap.sub_apply, h₁, h₂]
      abel
  }
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨κ z, ?_⟩
  intro x y
  have hzx : ⁅z, x⁆ = Dlin x := by
    have hx := congrArg (fun E : LieDerivation K S S => E x) hz
    simpa [D] using hx
  calc
    ω x y = κ (Dlin x) y := (hD x y).symm
    _ = κ ⁅z, x⁆ y := by rw [hzx]
    _ = κ z ⁅x, y⁆ := LieModule.traceForm_apply_lie_apply K S S z x y

end ReductiveGroups
