/-
Adapted from TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme (commit 48fe7a5f9),
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0 license.
Modified for the schubert-counting release (2027): the raw-coordinate group laws only, moved into
the namespace FlagVarieties.Foundations.GeneralLinearRaw and ported to Lean 4.37.0.
-/

module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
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
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.CharZero.Quotient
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
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.Control.Applicative
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Injective
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Observe
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Algebra.Group.Torsion
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Algebra.Star.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Basic
public import TauCeti.CategoryTheory.Thin
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Data.Finset.Image
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
public import TauCeti.LinearAlgebra.Matrix.Intertwining
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Logic.Equiv.Basic
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Flat.Tower
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Module.TensorProduct
public import TauCeti.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.RingTheory.TensorProduct.Quotient
public import TauCeti.Topology.Sheaves.Presheaf
public import TauCeti.Topology.Sheaves.SheafCondition.Sites
import all TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme

/-!
# Raw-coordinate laws of the general linear group scheme

Under the raw determinant-localization presentation `groupSchemeSpecIso`, the unit,
multiplication and inversion of `TauCeti.GeneralLinear.groupScheme` are induced by the raw counit,
comultiplication and antipode. The multiplication source is identified with the spectrum of the
tensor square of the raw coordinate ring. -/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace FlagVarieties.Foundations.GeneralLinearRaw

universe u

open AlgebraicGeometry MonObj MonoidalCategory WithConv TauCeti TauCeti.GeneralLinear

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The tensor square of the raw coordinate ring is identified with the tensor square of the
bundled coordinate Hopf algebra. -/
noncomputable def coordinateTensorAlgEquiv :
    CoordinateRing R n ⊗[R] CoordinateRing R n ≃ₐ[R]
      coordinateHopfAlgebra R n ⊗[R] coordinateHopfAlgebra R n :=
  Algebra.TensorProduct.congr
    (coordinateHopfAlgebraAlgEquiv R n) (coordinateHopfAlgebraAlgEquiv R n)

-- These three equalities are the coordinate-specific boundary between the bundled Hopf
-- operations used by `hopfSpec` and the raw determinant-localization operations exposed here.
private lemma coordinateHopfAlgebra_counitAlgHom :
    Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n) =
      (counit R n).comp (coordinateHopfAlgebraAlgEquiv R n).symm := by
  ext x
  simpa only [Bialgebra.counitAlgHom_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
    (coordinateHopfAlgebra_counit_apply R n
      ((coordinateHopfAlgebraAlgEquiv R n).symm x))

private lemma coordinateHopfAlgebra_comulAlgHom :
    Bialgebra.comulAlgHom R (coordinateHopfAlgebra R n) =
      (coordinateTensorAlgEquiv R n).toAlgHom.comp
        ((comul R n).comp (coordinateHopfAlgebraAlgEquiv R n).symm) := by
  ext x
  simpa only [Bialgebra.comulAlgHom_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, coordinateTensorAlgEquiv,
    Algebra.TensorProduct.congr_apply] using
      (coordinateHopfAlgebra_comul_apply R n
        ((coordinateHopfAlgebraAlgEquiv R n).symm x))

private lemma coordinateHopfAlgebra_antipodeAlgHom :
    HopfAlgebra.antipodeAlgHom R (coordinateHopfAlgebra R n) =
      (coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp
        ((antipode R n).comp (coordinateHopfAlgebraAlgEquiv R n).symm) := by
  ext x
  simpa only [HopfAlgebra.antipodeAlgHom_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
    (coordinateHopfAlgebra_antipode_apply R n
      ((coordinateHopfAlgebraAlgEquiv R n).symm x))

/-- The underlying scheme of the tensor square of the group scheme `GLₙ` is the fibre product over
`Spec R` of two copies of the spectrum of the coordinate Hopf algebra. -/
lemma groupScheme_tensor_X_left_bundled :
    ((groupScheme R n).X ⊗ (groupScheme R n).X).left =
      Limits.pullback
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (coordinateHopfAlgebra R n))))
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (coordinateHopfAlgebra R n)))) := by
  unfold groupScheme
  convert hopfSpec_obj_tensor_X_left R (coordinateHopfAlgebra R n) using 1

/-- The multiplication source is canonically the spectrum of the tensor square of the raw
determinant-localization coordinate ring. This combines the fibre-product presentation of the
product over `Spec R`, the standard affine pullback isomorphism, and the coordinate equivalence on
both tensor factors. -/
noncomputable def groupSchemeMulSourceIso :
    ((groupScheme R n).X ⊗ (groupScheme R n).X).left ≅
      Spec (CommRingCat.of (CoordinateRing R n ⊗[R] CoordinateRing R n)) :=
  eqToIso (groupScheme_tensor_X_left_bundled R n) ≪≫
    pullbackSpecIso R (coordinateHopfAlgebra R n) (coordinateHopfAlgebra R n) ≪≫
    Scheme.Spec.mapIso (coordinateTensorAlgEquiv R n).toRingEquiv.toCommRingCatIso.op

private lemma groupScheme_one_left_bundled :
    η[(groupScheme R n).X].left =
      Spec.map (CommRingCat.ofHom
        (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n))) ≫
      eqToHom (groupScheme_X_left R n).symm := by
  unfold groupScheme
  convert hopfSpec_obj_one_left R (coordinateHopfAlgebra R n) using 1

private lemma groupScheme_mul_left_bundled :
    μ[(groupScheme R n).X].left =
      eqToHom (groupScheme_tensor_X_left_bundled R n) ≫
        (pullbackSpecIso R (coordinateHopfAlgebra R n)
          (coordinateHopfAlgebra R n)).hom ≫
        Spec.map (CommRingCat.ofHom
          (Bialgebra.comulAlgHom R (coordinateHopfAlgebra R n))) ≫
        eqToHom (groupScheme_X_left R n).symm := by
  unfold groupScheme
  convert hopfSpec_obj_mul_left R (coordinateHopfAlgebra R n) using 1

private lemma groupScheme_inv_left_bundled :
    ι[(groupScheme R n).X].left =
      eqToHom (groupScheme_X_left R n) ≫
        Spec.map (CommRingCat.ofHom
          (HopfAlgebra.antipodeAlgHom R (coordinateHopfAlgebra R n))) ≫
        eqToHom (groupScheme_X_left R n).symm := by
  unfold groupScheme
  convert hopfSpec_obj_inv_left R (coordinateHopfAlgebra R n) using 1

/-- The unit of the general linear group scheme is induced by the raw coordinate counit. -/
@[simp]
lemma groupScheme_one_left :
    η[(groupScheme R n).X].left =
      Spec.map (CommRingCat.ofHom (counit R n)) ≫
        (groupSchemeSpecIso R n).inv := by
  rw [groupScheme_one_left_bundled, groupSchemeSpecIso]
  simp only [Iso.trans_inv, eqToIso.inv,
    Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
    RingEquiv.toCommRingCatIso_inv]
  rw [← Category.assoc]
  apply (cancel_mono (eqToHom (groupScheme_X_left R n).symm)).2
  rw [← Spec.map_comp]
  rw [Spec.map_inj]
  rw [← CommRingCat.ofHom_comp]
  exact congrArg (fun f : coordinateHopfAlgebra R n →ₐ[R] R ↦
    CommRingCat.ofHom (f : coordinateHopfAlgebra R n →+* R))
    (coordinateHopfAlgebra_counitAlgHom R n)

/-- Multiplication on the general linear group scheme is induced by the raw matrix-multiplication
comultiplication. The source presentation fixes the tensor-factor order representing ordinary
matrix multiplication. -/
@[simp]
lemma groupScheme_mul_left :
    μ[(groupScheme R n).X].left =
      (groupSchemeMulSourceIso R n).hom ≫
        Spec.map (CommRingCat.ofHom (comul R n)) ≫
        (groupSchemeSpecIso R n).inv := by
  rw [groupScheme_mul_left_bundled, groupSchemeMulSourceIso, groupSchemeSpecIso]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.op_hom,
    Scheme.Spec_map, Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom,
    Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, Iso.op_inv,
    RingEquiv.toCommRingCatIso_inv, Category.assoc]
  apply (cancel_epi (eqToHom (groupScheme_tensor_X_left_bundled R n))).2
  apply (cancel_epi
    (pullbackSpecIso R (coordinateHopfAlgebra R n)
      (coordinateHopfAlgebra R n)).hom).2
  simp only [← Category.assoc]
  apply (cancel_mono (eqToHom (groupScheme_X_left R n).symm)).2
  rw [← Spec.map_comp, ← Spec.map_comp]
  rw [Spec.map_inj]
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun f : coordinateHopfAlgebra R n →ₐ[R]
      coordinateHopfAlgebra R n ⊗[R] coordinateHopfAlgebra R n ↦
        CommRingCat.ofHom (f : coordinateHopfAlgebra R n →+*
          coordinateHopfAlgebra R n ⊗[R] coordinateHopfAlgebra R n))
    (coordinateHopfAlgebra_comulAlgHom R n)

/-- Inversion on the general linear group scheme is induced by the raw inverse-matrix antipode. -/
@[simp]
lemma groupScheme_inv_left :
    ι[(groupScheme R n).X].left =
      (groupSchemeSpecIso R n).hom ≫
        Spec.map (CommRingCat.ofHom (antipode R n)) ≫
        (groupSchemeSpecIso R n).inv := by
  rw [groupScheme_inv_left_bundled, groupSchemeSpecIso]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.op_hom,
    Scheme.Spec_map, Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom,
    Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, Iso.op_inv,
    RingEquiv.toCommRingCatIso_inv, Category.assoc]
  apply (cancel_epi (eqToHom (groupScheme_X_left R n))).2
  simp only [← Category.assoc]
  apply (cancel_mono (eqToHom (groupScheme_X_left R n).symm)).2
  rw [← Spec.map_comp, ← Spec.map_comp]
  rw [Spec.map_inj]
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun f : coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n ↦
      CommRingCat.ofHom (f : coordinateHopfAlgebra R n →+* coordinateHopfAlgebra R n))
    (coordinateHopfAlgebra_antipodeAlgHom R n)

end FlagVarieties.Foundations.GeneralLinearRaw
