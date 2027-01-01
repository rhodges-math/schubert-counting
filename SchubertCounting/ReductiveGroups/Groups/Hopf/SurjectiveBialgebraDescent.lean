module

public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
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
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Types.Images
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
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.Tower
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
public import TauCeti.Algebra.Bialgebra.Hom.Basic
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
import all TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-!
# Surjective Bialgebra Descent

Descent of bialgebra morphisms along a surjective coordinate morphism. -/

@[expose] public section

noncomputable section

namespace ReductiveGroups

variable {K A B C : Type*} [Field K]
  [CommRing A] [HopfAlgebra K A]
  [CommRing B] [HopfAlgebra K B]
  [CommRing C] [HopfAlgebra K C]

/-- If `φ` vanishes wherever the surjection `ρ` vanishes, then the Hopf kernel of `ρ` lies in the
kernel of `φ`. -/
theorem surjectiveBialgebra_ker_le
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (φ : A →ₐc[K] C) (hker : ∀ a : A, ρ a = 0 → φ a = 0) :
    (TauCeti.HopfIdeal.kerOfSurjective ρ hρ).toIdeal ≤
      RingHom.ker (φ : A →+* C) := by
  intro a ha
  rw [RingHom.mem_ker]
  exact hker a ((TauCeti.HopfIdeal.mem_kerOfSurjective ρ hρ).mp ha)

/-- A bialgebra morphism killing the kernel of a surjective morphism descends
to the original target, via its Hopf-ideal kernel quotient. -/
def surjectiveBialgebraDescend
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (φ : A →ₐc[K] C) (hker : ∀ a : A, ρ a = 0 → φ a = 0) : B →ₐc[K] C :=
  (Bialgebra.Quotient.liftBialgHom
    (TauCeti.HopfIdeal.kerOfSurjective ρ hρ).toIdeal φ
      (surjectiveBialgebra_ker_le ρ hρ φ hker)).comp
    (TauCeti.HopfIdeal.kerLiftBialgEquiv ρ hρ).symm.toBialgHom

/-- Descent composed with the original surjection recovers the given map. -/
theorem surjectiveBialgebraDescend_comp
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (φ : A →ₐc[K] C) (hker : ∀ a : A, ρ a = 0 → φ a = 0) :
    (surjectiveBialgebraDescend ρ hρ φ hker).comp ρ = φ := by
  ext a
  let I := TauCeti.HopfIdeal.kerOfSurjective ρ hρ
  let e := TauCeti.HopfIdeal.kerLiftBialgEquiv ρ hρ
  have he : e (Ideal.Quotient.mkₐ K I.toIdeal a) = ρ a := by
    exact TauCeti.HopfIdeal.kerLiftBialgHom_mk ρ hρ a
  change (Bialgebra.Quotient.liftBialgHom I.toIdeal φ
    (surjectiveBialgebra_ker_le ρ hρ φ hker))
    (e.symm (ρ a)) = φ a
  rw [← he, e.symm_apply_apply]
  exact Bialgebra.Quotient.liftBialgHom_mk I.toIdeal φ _ a

/-- The descended morphism is the unique one with this composite. -/
theorem surjectiveBialgebraDescend_unique
    (ρ : A →ₐc[K] B) (hρ : Function.Surjective ρ)
    (φ : A →ₐc[K] C) (hker : ∀ a : A, ρ a = 0 → φ a = 0)
    (ψ : B →ₐc[K] C) (hψ : ψ.comp ρ = φ) :
    ψ = surjectiveBialgebraDescend ρ hρ φ hker := by
  ext b
  obtain ⟨a, rfl⟩ := hρ b
  have h := congrArg (fun f : A →ₐc[K] C => f a) hψ
  have hd := congrArg (fun f : A →ₐc[K] C => f a)
    (surjectiveBialgebraDescend_comp ρ hρ φ hker)
  exact (by simpa only [BialgHom.comp_apply] using h.trans hd.symm)

end ReductiveGroups
