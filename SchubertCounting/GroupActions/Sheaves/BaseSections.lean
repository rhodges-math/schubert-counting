module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Limits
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
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.CategoryTheory.Subobject.Comma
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
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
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

/-! # sheaf sections over the base ring

The module on an arbitrary open is obtained by restricting the coordinate-ring
module structure along the structure morphism. No new global instance is installed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace GroupActions.SheafSections

universe u

variable (K : Type u) [CommRing K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- The structure map from the base ring to functions on an open subset. -/
def baseToSections (U : X.Opens) : K →+* Γ(X, U) :=
  (X.presheaf.map U.leTop.op).hom.comp (Scheme.Modules.baseRingToGlobalSections K X)

/-- Pullback along a morphism over the base preserves the image of every base scalar. -/
theorem baseGlobal_natural {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (c : K) :
    f.appTop (Scheme.Modules.baseRingToGlobalSections K Y c) =
      Scheme.Modules.baseRingToGlobalSections K X c := by
  simp only [Scheme.Modules.baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, CategoryTheory.comp_over]

omit [X.Over (Spec (.of K))] in
/-- A ring of regular coefficients acts on a module sheaf through global functions. -/
def scalarSectionsFunctor (ρ : K →+* Γ(X, ⊤)) :
    X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} K) X := by
  let F : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} K :=
    ModuleCat.restrictScalars ρ
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{u, u} F :=
    (ModuleCat.extendRestrictScalarsAdj ρ).rightAdjoint_preservesLimits
  let hF : (_root_.Opens.grothendieckTopology X).HasSheafCompose F :=
    CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize (F := F) _
  let forget : X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} Γ(X, ⊤)) X :=
    SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (op ⊤)
      (CategoryTheory.Limits.initialOpOfTerminal CategoryTheory.Limits.isTerminalTop)
  exact forget ⋙ @CategoryTheory.sheafCompose _ _ _ _ _ _
    (_root_.Opens.grothendieckTopology X) F hF

/-- The module sheaf, with scalars restricted along the structure morphism. -/
def baseSectionsFunctor : X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} K) X :=
  scalarSectionsFunctor K X (Scheme.Modules.baseRingToGlobalSections K X)

/-- sections on an open, viewed by the canonical base-ring sheaf functor. -/
abbrev overBase (M : X.Modules) (U : X.Opens) : ModuleCat.{u} K :=
  ((baseSectionsFunctor K X).obj M).obj.obj (op U)

/-- restriction of sections, made linear over the base ring. -/
def restrictOverBase (M : X.Modules) {U V : X.Opens} (i : U ⟶ V) :
    overBase K X M V →ₗ[K] overBase K X M U :=
  (((baseSectionsFunctor K X).obj M).obj.map i.op).hom

end GroupActions.SheafSections
