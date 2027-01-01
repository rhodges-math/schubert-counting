module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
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
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Data.DFinsupp.WellFounded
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
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.FinitePresentation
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

/-! # Proper schemes with zero tangent spaces are finite and reduced -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace.IrreducibleCloseds

universe u

attribute [local instance] specializationOrder

private theorem isField_stalk_of_zero_tangent (X : Scheme.{u}) [IsLocallyNoetherian X]
    (x : X) (h : Subsingleton (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X x)) :
    IsField (X.presheaf.stalk x) := by
  let k := IsLocalRing.ResidueField (X.presheaf.stalk x)
  let C := TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X x
  let : Subsingleton (Module.Dual k C) := h
  apply IsLocalRing.subsingleton_cotangentSpace_iff.mp
  apply (Module.finrank_zero_iff (R := k) (M := C)).mp
  rw [← Subspace.dual_finrank_eq]
  exact Module.finrank_eq_zero_of_subsingleton k (Module.Dual k C)

private theorem closed_points_of_field_stalks (X : Scheme.{u}) [JacobsonSpace X]
    (h : ∀ x ∈ closedPoints X, IsField (X.presheaf.stalk x)) (x : X) :
    x ∈ closedPoints X := by
  have hx : (closure ({x} : Set X)).Nonempty := ⟨x, subset_closure (Set.mem_singleton x)⟩
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hx isClosed_closure.isLocallyClosed
  have hxy : x ∈ Set.range (X.fromSpecStalk y) :=
    Scheme.range_fromSpecStalk.symm ▸ specializes_iff_mem_closure.mpr hy
  obtain ⟨p, hp⟩ := hxy
  let U : Unique (PrimeSpectrum (X.presheaf.stalk y)) :=
    @PrimeSpectrum.instUnique _ (h y hyc).toField
  have hpy : p = IsLocalRing.closedPoint _ := (U.uniq p).trans (U.uniq _).symm
  rwa [← hp, hpy, Scheme.fromSpecStalk_closedPoint]

/-- A proper scheme over a field whose tangent spaces vanish at all closed points
is finite and reduced. The local field criterion is Nakayama's lemma for the cotangent space. -/
theorem proper_finite_reduced_of_zero_tangent (K : Type u) [Field K] (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) [IsProper f]
    (h : ∀ x ∈ closedPoints X, Subsingleton (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X x)) :
    IsFinite f ∧ IsReduced X := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hc (x : X) (hx : x ∈ closedPoints X) : IsField (X.presheaf.stalk x) :=
    isField_stalk_of_zero_tangent X x (h x hx)
  have hfield (x : X) : IsField (X.presheaf.stalk x) :=
    hc x (closed_points_of_field_stalks X hc x)
  have hdim : topologicalKrullDim X ≤ 0 := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X)), Order.krullDim_eq_iSup_coheight]
    exact iSup_le fun x =>
      ((ringKrullDim_stalk_eq_coheight x).symm.trans
        (ringKrullDim_eq_zero_of_isField (hfield x))).le
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : IsArtinianScheme X :=
    { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have hreduced (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    let : Field (X.presheaf.stalk x) := (hfield x).toField
    infer_instance
  let : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := hreduced
  exact ⟨IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩,
    isReduced_of_isReduced_stalk X⟩

end Counting
