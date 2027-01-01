module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.MvPolynomial.Basic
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
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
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
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-! # Points of affine charts

Morphisms from the spectrum of a base ring into an affine scheme over that ring
are algebra homomorphisms into the base ring. For a polynomial ring, these morphisms
are determined by their coordinate values.

## Main definitions

* `GroupActions.affinePointsEquiv`: algebra homomorphisms as sections of an affine scheme.
* `GroupActions.affineSpacePointsEquiv`: coordinates of a point of affine space.

## Main results

* `GroupActions.affinePointsEquiv_apply`: the section attached to an algebra homomorphism.

## Implementation notes

The base ring and the affine coordinate ring belong to the same universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace GroupActions

universe u

variable {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]

/-- Algebra homomorphisms into the base ring are sections of the affine structure morphism. -/
noncomputable def affinePointsEquiv :
    (R →ₐ[K] K) ≃
      {p : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) //
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _} where
  toFun f := ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    rw [← Spec.map_comp]
    have hf : CommRingCat.ofHom (algebraMap K R) ≫ CommRingCat.ofHom f.toRingHom =
        𝟙 (CommRingCat.of K) := by
      ext r
      exact f.commutes r
    rw [hf]
    exact Scheme.Spec.map_id _⟩
  invFun p :=
    { (Spec.preimage p.val).hom with
      commutes' := fun r => by
        have hp := congrArg Spec.preimage p.property
        rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at hp
        exact ConcreteCategory.congr_hom hp r }
  left_inv f := by
    ext r
    change (Spec.preimage (Spec.map (CommRingCat.ofHom f.toRingHom))).hom r = f r
    rw [Spec.preimage_map]
    rfl
  right_inv p := by
    apply Subtype.ext
    exact Spec.map_preimage p.val

/-- The section associated to an algebra homomorphism is its spectrum morphism. -/
theorem affinePointsEquiv_apply (f : R →ₐ[K] K) :
    (affinePointsEquiv f).val = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

section Coordinates

universe v w

variable {k : Type (max v w)} [CommRing k] (ι : Type w)

/-- Points of affine space over a ring are tuples of elements of that ring. -/
noncomputable def affineSpacePointsEquiv :
    {p : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (MvPolynomial ι k)) //
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial ι k))) = 𝟙 _} ≃
      (ι → k) :=
  affinePointsEquiv.symm.trans
    { toFun := fun f i => f (MvPolynomial.X i)
      invFun := MvPolynomial.aeval
      left_inv := fun f => MvPolynomial.algHom_ext fun i =>
        MvPolynomial.aeval_X (fun j => f (MvPolynomial.X j)) i
      right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i }

end Coordinates

section Field

variable {L A : Type u} [Field L] [CommRing A] [Algebra L A]

/-- The scheme point of an affine rational point is the prime ideal given by its kernel. -/
theorem affinePointsEquiv_prime (f : A →ₐ[L] L) :
    (affinePointsEquiv f).val (IsLocalRing.closedPoint L) =
      (⟨RingHom.ker (f : A →+* L), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) := by
  apply PrimeSpectrum.ext
  change Ideal.comap f.toRingHom (IsLocalRing.maximalIdeal L) = RingHom.ker (f : A →+* L)
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

end Field

end GroupActions
