module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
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
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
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

/-!
# A common-source image for gluing quotient module sheaves

The object constructed here is the image of a morphism to a product of
module sheaves. Its local comparison is an isomorphism when the local quotient
maps have the same kernels on the chart in question. The overlap module derives
this sectionwise kernel condition from transition isomorphisms.
-/

@[expose] public section

noncomputable section

namespace FlagVarieties.Foundations.ModuleSheafGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable {X : Scheme.{u}} {I : Type u}

/-- A mono of module sheaves is injective on every open's sections. -/
theorem mono_app_injective {M N : X.Modules} (f : M ⟶ N) [Mono f] (W : X.Opens) :
    Function.Injective (f.app W) := by
  let F : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj (.op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (.op W)
  have : PreservesLimitsOfSize.{u, u} F :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u}
      (SheafOfModules.evaluation.{u} X.ringCatSheaf (.op W)))
  have : Mono (F.map f) := inferInstance
  exact (ModuleCat.mono_iff_injective (F.map f)).mp this

/-- Sections of a product of module sheaves are determined by their projections. -/
theorem product_app_ext (P : I → X.Modules) (W : X.Opens)
    (x y : Γ(∏ᶜ P, W))
    (h : ∀ i, (Pi.π P i).app W x = (Pi.π P i).app W y) : x = y := by
  let F : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj (.op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (.op W)
  have : PreservesLimitsOfSize.{u, u} F :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u}
      (SheafOfModules.evaluation.{u} X.ringCatSheaf (.op W)))
  exact Concrete.isLimit_ext _ (isLimitOfPreserves F (limit.isLimit (Discrete.functor P)))
    x y (fun i => h i.as)

variable (E : X.Modules) (P : I → X.Modules) (t : ∀ i, E ⟶ P i)

/-- The simultaneous sheaf map to all local pushforwards. -/
def familyMap : E ⟶ ∏ᶜ P := Pi.lift t

/-- The global module sheaf, defined as a categorical image rather than by gluing data. -/
abbrev quotientImage : X.Modules := image (familyMap E P t)

/-- The canonical epimorphism from the original global source. -/
def quotientMap : E ⟶ quotientImage E P t := factorThruImage (familyMap E P t)

/-- The categorical image factor from the common source is epimorphic. -/
instance quotientMap_epi : Epi (quotientMap E P t) := by
  unfold quotientMap
  infer_instance

/-- The comparison to the `i`-th pushed-forward local quotient. -/
def quotientComponent (i : I) : quotientImage E P t ⟶ P i :=
  image.ι (familyMap E P t) ≫ Pi.π P i

/-- Each image component recovers the corresponding morphism from the common source. -/
@[reassoc (attr := simp)]
theorem quotientMap_component (i : I) :
    quotientMap E P t ≫ quotientComponent E P t i = t i := by
  have hfac := congrArg (fun f : E ⟶ ∏ᶜ P => f ≫ Pi.π P i) (image.fac (familyMap E P t))
  have hproj : familyMap E P t ≫ Pi.π P i = t i := Pi.lift_comp_π t i
  exact (Category.assoc _ _ _).symm.trans (hfac.trans hproj)

/-- A section killed by every component is killed by the image quotient. -/
theorem quotientMap_app_eq_zero (W : X.Opens) (x : Γ(E, W))
    (h : ∀ i, (t i).app W x = 0) : (quotientMap E P t).app W x = 0 := by
  apply mono_app_injective (image.ι (familyMap E P t)) W
  rw [map_zero]
  change ((quotientMap E P t ≫ image.ι (familyMap E P t)).app W) x = 0
  rw [show quotientMap E P t ≫ image.ι (familyMap E P t) = familyMap E P t from image.fac _]
  apply product_app_ext P W
  intro i
  rw [map_zero]
  change ((familyMap E P t ≫ Pi.π P i).app W) x = 0
  simpa [familyMap] using h i

variable (U : X.Opens) (i : I)

/-- The restriction of the global comparison to a chart. -/
def localComponent : (quotientImage E P t).restrict U.ι ⟶ (P i).restrict U.ι :=
  (Scheme.Modules.restrictFunctor U.ι).map (quotientComponent E P t i)

/-- Restriction preserves the common-source component factorization. -/
@[reassoc (attr := simp)]
theorem restrict_quotientMap_component :
    (Scheme.Modules.restrictFunctor U.ι).map (quotientMap E P t) ≫
      localComponent E P t U i = (Scheme.Modules.restrictFunctor U.ι).map (t i) := by
  rw [localComponent, ← Functor.map_comp, quotientMap_component]

/-- Kernel agreement on the subopens of a chart makes the global quotient
annihilate the kernel of that chart's quotient. -/
theorem local_kernel_quotientMap_eq_zero
    (h : ∀ (W : X.Opens), W ≤ U → ∀ x : Γ(E, W),
      (t i).app W x = 0 → ∀ j, (t j).app W x = 0) :
    kernel.ι ((Scheme.Modules.restrictFunctor U.ι).map (t i)) ≫
      (Scheme.Modules.restrictFunctor U.ι).map (quotientMap E P t) = 0 := by
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  change (quotientMap E P t).app (U.ι ''ᵁ V)
    ((kernel.ι ((Scheme.Modules.restrictFunctor U.ι).map (t i))).app V x) = 0
  apply quotientMap_app_eq_zero
  apply h (U.ι ''ᵁ V)
  · exact le_trans (Scheme.Hom.image_mono U.ι le_top) (by simp)
  · have hk := congrArg (fun f => (f.app V) x)
      (kernel.condition ((Scheme.Modules.restrictFunctor U.ι).map (t i)))
    exact hk

/-- The inverse local comparison is descended through the local epi. -/
def localInverse
    [Epi ((Scheme.Modules.restrictFunctor U.ι).map (t i))]
    (h : ∀ (W : X.Opens), W ≤ U → ∀ x : Γ(E, W),
      (t i).app W x = 0 → ∀ j, (t j).app W x = 0) :
    (P i).restrict U.ι ⟶ (quotientImage E P t).restrict U.ι :=
  Abelian.epiDesc ((Scheme.Modules.restrictFunctor U.ι).map (t i))
    ((Scheme.Modules.restrictFunctor U.ι).map (quotientMap E P t))
    (local_kernel_quotientMap_eq_zero E P t U i h)

/-- The descended local inverse factors the common source through its restricted quotient. -/
@[reassoc (attr := simp)]
theorem local_map_inverse
    [Epi ((Scheme.Modules.restrictFunctor U.ι).map (t i))]
    (h : ∀ (W : X.Opens), W ≤ U → ∀ x : Γ(E, W),
      (t i).app W x = 0 → ∀ j, (t j).app W x = 0) :
    (Scheme.Modules.restrictFunctor U.ι).map (t i) ≫ localInverse E P t U i h =
      (Scheme.Modules.restrictFunctor U.ι).map (quotientMap E P t) := by
  apply Abelian.comp_epiDesc

/-- The image restricts to the local quotient. No global-section
surjectivity is used; only the local epimorphism is needed. -/
def localIso
    [Epi ((Scheme.Modules.restrictFunctor U.ι).map (t i))]
    (h : ∀ (W : X.Opens), W ≤ U → ∀ x : Γ(E, W),
      (t i).app W x = 0 → ∀ j, (t j).app W x = 0) :
    (quotientImage E P t).restrict U.ι ≅ (P i).restrict U.ι where
  hom := localComponent E P t U i
  inv := localInverse E P t U i h
  hom_inv_id := by
    apply (cancel_epi ((Scheme.Modules.restrictFunctor U.ι).map (quotientMap E P t))).mp
    simp only [← Category.assoc, restrict_quotientMap_component, local_map_inverse,
      Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi ((Scheme.Modules.restrictFunctor U.ι).map (t i))).mp
    simp only [← Category.assoc, local_map_inverse, restrict_quotientMap_component,
      Category.comp_id]

end FlagVarieties.Foundations.ModuleSheafGluing
