module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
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
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TautoSet
public import Mathlib.Tactic.TypeStar

/-! # Affine projection by elimination of the generic fibre -/

@[expose] public section

namespace Counting

universe u v w

/-- If a polynomial locus admits no point with algebraically independent base coordinates,
its projection vanishes on a nonzero base polynomial. A prime ideal disjoint from the nonzero
base polynomials would otherwise supply a point over its fraction field. -/
theorem exists_polynomial_of_no_generic {K : Type u} [Field K]
    {ι : Type v} {κ : Type w} (I : Ideal (MvPolynomial (ι ⊕ κ) K))
    (h : ∀ (L : Type (max u v w)) [Field L] [Algebra K L]
        (x : ι → L) (y : κ → L), AlgebraicIndependent K x →
      (∀ p ∈ I, MvPolynomial.aeval (Sum.elim x y) p = 0) → False) :
    ∃ q : MvPolynomial ι K, q ≠ 0 ∧
      MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) q ∈ I := by
  classical
  by_contra hnone
  let r : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ κ) K := MvPolynomial.rename Sum.inl
  let S : Submonoid (MvPolynomial (ι ⊕ κ) K) :=
    (nonZeroDivisors (MvPolynomial ι K)).map r.toRingHom
  have hd : Disjoint (I : Set (MvPolynomial (ι ⊕ κ) K)) (S : Set _) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hp ⟨q, hq, rfl⟩
    exact hnone ⟨q, mem_nonZeroDivisors_iff_ne_zero.mp hq, hp⟩
  obtain ⟨P, hP, hIP, hPd⟩ := I.exists_le_prime_disjoint S hd
  let : P.IsPrime := hP
  let Q := MvPolynomial (ι ⊕ κ) K ⧸ P
  let L := FractionRing Q
  let f : MvPolynomial (ι ⊕ κ) K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
  let x (i : ι) := f (MvPolynomial.X (Sum.inl i))
  let y (j : κ) := f (MvPolynomial.X (Sum.inr j))
  have hfx : MvPolynomial.aeval x = f.comp r :=
    MvPolynomial.algHom_ext fun i => by simp [x, r]
  have hf : MvPolynomial.aeval (Sum.elim x y) = f :=
    MvPolynomial.algHom_ext fun j => by cases j <;> simp [x, y]
  have hfr (q : MvPolynomial ι K) (hq : f (r q) = 0) : q = 0 := by
    by_contra hne
    have hmk : Ideal.Quotient.mk P (r q) = 0 := (IsFractionRing.injective Q L) (by
      change f (r q) = (algebraMap Q L) 0
      rwa [map_zero])
    exact Set.disjoint_left.mp hPd (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
      ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩
  have hx : AlgebraicIndependent K x := by
    change Function.Injective (MvPolynomial.aeval x)
    rw [hfx]
    exact (injective_iff_map_eq_zero _).mpr hfr
  apply h L x y hx
  intro p hp
  rw [hf]
  have hmk : Ideal.Quotient.mk P p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hp)
  change algebraMap Q L (Ideal.Quotient.mk P p) = 0
  rw [hmk, map_zero]

end Counting
