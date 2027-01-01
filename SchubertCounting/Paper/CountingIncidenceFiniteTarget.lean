module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.PointsPi
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring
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
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Products.Associator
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
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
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
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Spectrum.Prime.TensorProduct
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology

/-! # Monomorphisms onto finite reduced schemes over an algebraically closed field -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [Module.Finite K R] [_root_.IsReduced R]

/-- A finite reduced algebra over an algebraically closed field splits as a
product of copies of that field, one for each maximal ideal. -/
def finiteReducedAlgEquivPi : R ≃ₐ[K] (MaximalSpectrum R → K) := by
  classical
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  let e (m : MaximalSpectrum R) : (R ⧸ m.asIdeal) ≃ₐ[K] K := by
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact (AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ((IsArtinianRing.equivPi R).restrictScalars K).trans (AlgEquiv.piCongrRight e)

variable {X Y : Scheme}

/-- A monomorphism from an affine scheme onto all field-valued points of a
finite reduced scheme over an algebraically closed field is an isomorphism. -/
theorem isIso_of_mono_finite_reduced_fieldPoints (f : X ⟶ Y) [IsAffine X] [Mono f]
    (y : Y ⟶ Spec (.of K)) [IsFinite y] [AlgebraicGeometry.IsReduced Y]
    (h : ∀ p : Spec (.of K) ⟶ Y, p ≫ y = 𝟙 _ →
      ∃ q : Spec (.of K) ⟶ X, q ≫ f = p) : IsIso f := by
  let : IsAffine Y := isAffine_of_isAffineHom y
  let R := Γ(Y, ⊤)
  let base := Y.isoSpec.inv ≫ y
  obtain ⟨r, hr⟩ := Spec.map_surjective base
  let : Algebra K R := r.hom.toAlgebra
  have hrMap : Spec.map (CommRingCat.ofHom (algebraMap K R)) = base := hr
  let : IsFinite (Spec.map r) := by
    rw [hr]
    exact inferInstanceAs (IsFinite (Y.isoSpec.inv ≫ y))
  let : Module.Finite K R := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff r).mp ‹_›)
  let : AlgebraicGeometry.IsReduced (Spec R) := isReduced_of_isOpenImmersion Y.isoSpec.inv
  let : _root_.IsReduced R := (affine_isReduced_iff R).mp ‹_›
  let D := MaximalSpectrum R → K
  let a : R ≃ₐ[K] D := finiteReducedAlgEquivPi
  let E : Spec (.of D) ≅ Y :=
    (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op).trans Y.isoSpec.symm
  have hBase : E.hom ≫ y = Spec.map (CommRingCat.ofHom (algebraMap K D)) := by
    change (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Y.isoSpec.inv) ≫ y = _
    rw [Category.assoc]
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ base = _
    rw [← hrMap, ← Spec.map_comp]
    congr 1
    ext x
    exact congrFun (a.commutes x) _
  let rings (_ : MaximalSpectrum R) := CommRingCat.of K
  let p (m : MaximalSpectrum R) := pointsPi rings Y E.hom m
  have hp (m : MaximalSpectrum R) : p m ≫ y = 𝟙 _ := by
    change (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : MaximalSpectrum R => K) m)) ≫
      E.hom) ≫ y = _
    rw [Category.assoc, hBase, ← Spec.map_comp, ← Spec.map_id]
    congr 1
  choose q hq using fun m => h (p m) (hp m)
  obtain ⟨g, hg⟩ := pointsPi_surjective_of_isAffine rings X q
  have hgE : g ≫ f = E.hom := by
    apply pointsPi_injective rings Y
    funext m
    rw [pointsPi, ← Category.assoc]
    change pointsPi rings X g m ≫ f = p m
    rw [hg, hq]
  let j := E.inv ≫ g
  have hj : j ≫ f = 𝟙 _ := by rw [Category.assoc, hgE, E.inv_hom_id]
  exact ⟨j, (cancel_mono f).mp (by rw [Category.assoc, hj, Category.comp_id, Category.id_comp]), hj⟩

end

end Counting
