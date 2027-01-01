module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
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
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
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

/-!
# Pullback on function fields

A dominant morphism sends the generic point of an irreducible scheme to the generic point.
Its map on stalks therefore gives pullback on function fields. For an open immersion this
pullback is an isomorphism.

## Main definitions

* `functionFieldMap`: the pullback homomorphism of a dominant morphism.
* `openFunctionFieldEquiv`: the function-field isomorphism of a dominant open immersion.

## Main results

* `map_genericPoint`: dominant morphisms preserve generic points.
* `functionFieldMap_germ`: pullback of a regular function agrees with pullback on sections.
-/

@[expose] public section

namespace GroupActions

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]

/-- A dominant morphism between irreducible schemes sends generic point to generic point. -/
theorem map_genericPoint (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec X).image f.continuous

/-- The pullback on function fields induced by a dominant morphism of irreducible schemes. -/
def functionFieldMap (f : X ⟶ Y) [IsDominant f] :
    Y.functionField →+* X.functionField :=
  ((Y.presheaf.stalkCongr (.of_eq (map_genericPoint f).symm)).hom ≫
    f.stalkMap (genericPoint X)).hom

omit [IrreducibleSpace X] [IrreducibleSpace Y] in
private lemma stalkMap_comp_congr {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (hxy : f x = y) (hyz : g y = z) :
    (Z.presheaf.stalkCongr (.of_eq (hxy ▸ hyz).symm)).hom ≫
      (f ≫ g).stalkMap x =
    (Z.presheaf.stalkCongr (.of_eq hyz.symm)).hom ≫ g.stalkMap y ≫
      (Y.presheaf.stalkCongr (.of_eq hxy.symm)).hom ≫ f.stalkMap x := by
  subst y
  subst z
  change Z.presheaf.stalkSpecializes (specializes_refl (g (f x))) ≫
      (f ≫ g).stalkMap x =
    Z.presheaf.stalkSpecializes (specializes_refl (g (f x))) ≫ g.stalkMap (f x) ≫
      Y.presheaf.stalkSpecializes (specializes_refl (f x)) ≫ f.stalkMap x
  simp only [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp,
    Scheme.Hom.stalkMap_comp]

omit [IrreducibleSpace X] [IrreducibleSpace Y] in
private lemma stalkMap_germ_congr (f : X ⟶ Y) (x : X) (y : Y) (hxy : f x = y)
    (U : Y.Opens) (hy : y ∈ U) :
    Y.presheaf.germ U y hy ≫ (Y.presheaf.stalkCongr (.of_eq hxy.symm)).hom ≫
      f.stalkMap x =
    f.app U ≫ X.presheaf.germ (f ⁻¹ᵁ U) x (by
      change f x ∈ U
      rw [hxy]
      exact hy) := by
  subst y
  change Y.presheaf.germ U (f x) hy ≫
      Y.presheaf.stalkSpecializes (specializes_refl (f x)) ≫ f.stalkMap x = _
  simpa only [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] using
    f.germ_stalkMap U x hy

/-- Pullback on function fields sends the germ of a regular function to the germ
of its pullback on sections. -/
theorem functionFieldMap_germ (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) [Nonempty U]
    [Nonempty (f ⁻¹ᵁ U)] (s : Γ(Y, U)) :
    functionFieldMap f (Y.germToFunctionField U s) =
      X.germToFunctionField (f ⁻¹ᵁ U) (f.app U s) := by
  have hy : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  exact congrArg (fun h : Γ(Y, U) ⟶ X.functionField ↦ h s)
    (stalkMap_germ_congr f (genericPoint X) (genericPoint Y) (map_genericPoint f) U hy)

/-- A dominant open immersion induces an isomorphism on function fields. -/
def openFunctionFieldEquiv (f : X ⟶ Y) [IsDominant f] [IsOpenImmersion f] :
    Y.functionField ≃+* X.functionField :=
  (asIso ((Y.presheaf.stalkCongr (.of_eq (map_genericPoint f).symm)).hom ≫
    f.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv

end

end GroupActions
