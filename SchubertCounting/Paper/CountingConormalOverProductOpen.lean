module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.Order.Hom.CompleteLattice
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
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
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.InvSubmonoid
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

/-! # Finite products of open immersions over a common scheme -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u
variable {B : Scheme.{u}} {J : Type u} [Fintype J]
variable {F G : J → Over B} (f : ∀ j, F j ⟶ G j)
variable [∀ j, IsOpenImmersion (f j).left]

/-- In the relative product, impose each component's open membership condition. -/
def overProductOpen : (∏ᶜ G).left.Opens :=
  Finset.univ.inf fun j => (Pi.π G j).left ⁻¹ᵁ (f j).left.opensRange

/-- A point lies in the product open exactly when each component lies in the image of its open
immersion. -/
theorem mem_overProductOpen (x : (∏ᶜ G).left) :
    x ∈ overProductOpen f ↔ ∀ j, (Pi.π G j).left x ∈ Set.range (f j).left := by
  classical
  let U (j : J) := (Pi.π G j).left ⁻¹ᵁ (f j).left.opensRange
  have h (s : Finset J) : x ∈ s.inf U ↔ ∀ j ∈ s, x ∈ U j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.inf_insert, Opens.mem_inf, ih]
  exact (h Finset.univ).trans (by simp [U])

local notation "U" => overProductOpen f

/-- The open `overProductOpen f` of the product of the `G j`, as an object over `B`. -/
abbrev overProductOpenObj : Over B :=
  Over.mk ((U).ι ≫ (∏ᶜ G).hom)

private abbrev overProductOpenInclusion : overProductOpenObj f ⟶ ∏ᶜ G :=
  Over.homMk (U).ι rfl

/-- The product of the open immersions `f j` lands in the open `overProductOpen f`. -/
theorem overProductMap_range_subset :
    Set.range (Limits.Pi.map f).left ⊆ Set.range (U).ι := by
  rintro x ⟨y, rfl⟩
  rw [(U).range_ι]
  apply (mem_overProductOpen f _).mpr
  intro j
  have h := congrArg Over.Hom.left (Limits.Pi.map_π f j)
  change (Limits.Pi.map f).left ≫ (Pi.π G j).left = (Pi.π F j).left ≫ (f j).left at h
  exact ⟨(Pi.π F j).left y, (congrArg (fun g : (∏ᶜ F).left ⟶ (G j).left => g y) h).symm⟩

/-- The product of the open immersions `f j`, as a morphism into the open `overProductOpen f`. -/
def overProductToOpen : ∏ᶜ F ⟶ overProductOpenObj f :=
  Over.homMk (IsOpenImmersion.lift (U).ι (Limits.Pi.map f).left (overProductMap_range_subset f)) (by
    change _ ≫ (U).ι ≫ (∏ᶜ G).hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

/-- On the open `overProductOpen f`, the `j`-th projection lands in the range of `f j`. -/
theorem overProductOpenComponent_range (j : J) :
    Set.range ((U).ι ≫ (Pi.π G j).left) ⊆ Set.range (f j).left := by
  rintro _ ⟨x, rfl⟩
  exact (mem_overProductOpen f ((U).ι x)).mp x.property j

/-- The `j`-th projection of the open `overProductOpen f`, lifted through `f j`. -/
def overProductOpenComponent (j : J) : overProductOpenObj f ⟶ F j := by
  let l : (U).toScheme ⟶ (F j).left :=
    IsOpenImmersion.lift (f j).left ((U).ι ≫ (Pi.π G j).left) (overProductOpenComponent_range f j)
  have hL : l ≫ (f j).left = (U).ι ≫ (Pi.π G j).left := IsOpenImmersion.lift_fac _ _ _
  refine Over.homMk l ?_
  rw [← Over.w (f j), ← Category.assoc, hL, Category.assoc, Over.w]
  rfl

/-- The morphism from the open `overProductOpen f` to the product of the `F j`, with the lifted
projections as components. -/
def overProductOpenFrom : overProductOpenObj f ⟶ ∏ᶜ F :=
  Pi.lift (overProductOpenComponent f)

@[reassoc]
private theorem overProductOpenComponent_comp (j : J) :
    overProductOpenComponent f j ≫ f j = overProductOpenInclusion f ≫ Pi.π G j :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

@[reassoc]
private theorem overProductToOpen_comp :
    overProductToOpen f ≫ overProductOpenInclusion f = Limits.Pi.map f :=
  by
  apply Over.OverMorphism.ext
  change IsOpenImmersion.lift (U).ι (Limits.Pi.map f).left (overProductMap_range_subset f) ≫ (U).ι =
      _
  exact IsOpenImmersion.lift_fac _ _ _

@[reassoc]
private theorem overProductOpenFrom_comp :
    overProductOpenFrom f ≫ Limits.Pi.map f = overProductOpenInclusion f := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, overProductOpenFrom, Pi.lift_comp_π,
    overProductOpenComponent_comp]

/-- The product of the open immersions is the simultaneous open in the relative product. -/
def overProductOpenIso : ∏ᶜ F ≅ overProductOpenObj f where
  hom := overProductToOpen f
  inv := overProductOpenFrom f
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    apply Over.OverMorphism.ext
    apply (cancel_mono (f j).left).mp
    change (((overProductToOpen f ≫ overProductOpenFrom f) ≫ Pi.π F j) ≫ f j).left =
      (((𝟙 (∏ᶜ F)) ≫ Pi.π F j) ≫ f j).left
    congr 1
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Limits.Pi.map_π,
      ← Category.assoc (overProductOpenFrom f), overProductOpenFrom_comp, ← Category.assoc,
      overProductToOpen_comp, Limits.Pi.map_π]
  inv_hom_id := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (U).ι).mp
    change ((overProductOpenFrom f ≫ overProductToOpen f) ≫ overProductOpenInclusion f).left =
      ((𝟙 (overProductOpenObj f)) ≫ overProductOpenInclusion f).left
    congr 1
    rw [Category.id_comp, Category.assoc, overProductToOpen_comp, overProductOpenFrom_comp]

/-- The product of the open immersions factors through the product open. -/
theorem overProductMap_eq_iso_comp :
    (Limits.Pi.map f).left = (overProductOpenIso f).hom.left ≫ (U).ι :=
  (congrArg Over.Hom.left (overProductToOpen_comp f)).symm

/-- A finite product of open immersions over the base is an open immersion. -/
instance overProductMap_isOpenImmersion : IsOpenImmersion (Limits.Pi.map f).left := by
  rw [overProductMap_eq_iso_comp f]
  change IsOpenImmersion ((Over.forget B).map (overProductOpenIso f).hom ≫ (U).ι)
  infer_instance

/-- The image of a finite product of open immersions is the simultaneous open. -/
theorem overProductMap_opensRange : (Limits.Pi.map f).left.opensRange = U := by
  apply Opens.ext
  change Set.range (Limits.Pi.map f).left = (U : Set (∏ᶜ G).left)
  rw [overProductMap_eq_iso_comp f]
  have hr :=
      Scheme.Hom.opensRange_comp_of_isIso ((Over.forget B).map (overProductOpenIso f).hom) (U).ι
  exact (congrArg SetLike.coe hr).trans (U).range_ι

end

end Counting
