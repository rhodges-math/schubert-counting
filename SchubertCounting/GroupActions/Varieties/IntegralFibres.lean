module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.KrullDimension.Integral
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
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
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
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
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
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Congruence.Ring
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
public import TauCeti.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.KrullDimension.ClosedCover

/-! # Dimensions after scalar extension of integral maps

An injective integral ring map induces a surjective morphism on spectra. Surjectivity
persists under scalar extension, so the going-up and incomparability comparisons give
equality of the scalar-extended Krull dimensions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace GroupActions

universe u

/-- Scalar extension of an injective integral map preserves the base ring's Krull dimension. -/
theorem ringKrullDim_tensor_of_integral (R A C : Type u) [CommRing R] [CommRing A]
    [CommRing C] [Algebra R A] [Algebra R C] [Algebra.IsIntegral R A]
    [FaithfulSMul R A] : ringKrullDim (C ⊗[R] A) = ringKrullDim C := by
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    ⟨Algebra.IsIntegral.comap_surjective R A⟩
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[R] A)))) := by
    rw [← pullbackSpecIso_inv_fst' R C A]
    infer_instance
  have hs : Function.Surjective (PrimeSpectrum.comap (algebraMap C (C ⊗[R] A))) :=
    (Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[R] A)))).surjective
  exact TauCeti.ringKrullDim_le_of_isIntegral.antisymm
    (TauCeti.ringKrullDim_le_of_hasGoingUp_of_surjective hs)

/-- Every field fibre of an injective integral polynomial normalization has the
dimension given by its number of parameters. -/
theorem ringKrullDim_fibre_of_normalization (R A k : Type u) [CommRing R]
    [CommRing A] [Field k] [Algebra R A] [Algebra R k] (n : ℕ)
    (f : MvPolynomial (Fin n) R →ₐ[R] A) (hinj : Function.Injective f)
    (hint : f.IsIntegral) : ringKrullDim (k ⊗[R] A) = n := by
  let P := MvPolynomial (Fin n) R
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.IsIntegral P A := ⟨hint⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  let e : ((P ⊗[R] k) ⊗[P] A) ≃+* (k ⊗[R] A) :=
    (Algebra.TensorProduct.comm P (P ⊗[R] k) A).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange R P P A k).toRingEquiv.trans
        (Algebra.TensorProduct.comm R A k).toRingEquiv)
  let e' : (P ⊗[R] k) ≃+* MvPolynomial (Fin n) k :=
    (Algebra.TensorProduct.comm R P k).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv R k).toRingEquiv
  calc
    ringKrullDim (k ⊗[R] A) = ringKrullDim ((P ⊗[R] k) ⊗[P] A) :=
      (ringKrullDim_eq_of_ringEquiv e).symm
    _ = ringKrullDim (P ⊗[R] k) := ringKrullDim_tensor_of_integral P A (P ⊗[R] k)
    _ = ringKrullDim (MvPolynomial (Fin n) k) := ringKrullDim_eq_of_ringEquiv e'
    _ = n := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

end GroupActions
