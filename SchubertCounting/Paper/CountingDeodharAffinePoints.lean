module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Nilpotent.Lemmas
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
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
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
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
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # Testing affine algebra identities on geometric points -/

@[expose] public section

namespace Counting

noncomputable section

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

private def algebraicClosurePoint (I : Ideal R) [I.IsMaximal] : R →ₐ[k] AlgebraicClosure k :=
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
  (IsAlgClosed.lift : (R ⧸ I) →ₐ[k] AlgebraicClosure k).comp (Ideal.Quotient.mkₐ k I)

private theorem algebraicClosurePoint_eq_zero_iff (I : Ideal R) [I.IsMaximal] (x : R) :
    algebraicClosurePoint (k := k) I x = 0 ↔ x ∈ I := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
  let f : (R ⧸ I) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  change f.toRingHom (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [← map_zero f.toRingHom, f.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- In an affine algebra of finite type, a function invertible at all
geometric points is invertible. -/
theorem isUnit_iff_all_algClosure_points_ne_zero (x : R) :
    IsUnit x ↔ ∀ f : R →ₐ[k] AlgebraicClosure k, f x ≠ 0 := by
  refine ⟨fun hx f => (hx.map f).ne_zero, ?_⟩
  intro h
  by_contra hx
  obtain ⟨I, hI, hspan⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (fun e => hx (Ideal.span_singleton_eq_top.mp e))
  let : I.IsMaximal := hI
  exact h (algebraicClosurePoint I)
    ((algebraicClosurePoint_eq_zero_iff I x).mpr (hspan (Ideal.subset_span rfl)))

/-- Two functions in a reduced affine algebra of finite type are equal if they
agree at every geometric point. -/
theorem eq_of_all_algClosure_points [IsReduced R] {x y : R}
    (h : ∀ f : R →ₐ[k] AlgebraicClosure k, f x = f y) : x = y := by
  let : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hJ : x - y ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson]
    refine Ideal.mem_sInf.mpr fun I hI => ?_
    let : I.IsMaximal := hI.2
    exact (algebraicClosurePoint_eq_zero_iff I (x - y)).mp (by
      rw [map_sub, h, sub_self])
  have hNil : x - y ∈ nilradical R := by
    rw [nilradical, Ideal.radical_eq_jacobson]
    exact hJ
  rw [nilradical_eq_zero] at hNil
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hNil)

end

end Counting
