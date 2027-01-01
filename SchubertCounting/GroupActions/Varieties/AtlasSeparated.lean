module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.AlgebraicGeometry.PullbackCarrier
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
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.RingHom.EssFiniteType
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

/-! # Separatedness from overlap graphs

The diagonal of a glued scheme restricts on each chart product to its overlap graph.
Closedness of all these graphs therefore gives separatedness over the base.

## Main definitions

* `gluedOverlapGraph`: the two overlap inclusions mapped to the product over the base.

## Main results

* `gluedOverlapGraph_fst`, `gluedOverlapGraph_snd`: the graph projections.
* `separated_of_glued_graphs`: closed overlap graphs give a separated structure morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace GroupActions

universe u

variable (D : Scheme.GlueData.{u}) {S : Scheme.{u}} (s : D.glued ⟶ S)

/-- The two overlap projections determine a morphism into the product over the base. -/
noncomputable def gluedOverlapGraph (i j : D.J) :
    D.V (i, j) ⟶ pullback (D.ι i ≫ s) (D.ι j ≫ s) :=
  pullback.lift (D.f i j) (D.t i j ≫ D.f j i) (by
    simpa only [Category.assoc] using congrArg (fun f => f ≫ s) (D.glue_condition i j).symm)

/-- The first projection of the overlap graph is the original overlap inclusion. -/
@[reassoc (attr := simp)]
theorem gluedOverlapGraph_fst (i j : D.J) :
    gluedOverlapGraph D s i j ≫ pullback.fst _ _ = D.f i j := by
  simp only [gluedOverlapGraph, pullback.lift_fst]

/-- The second projection of the overlap graph is the inclusion after transition. -/
@[reassoc (attr := simp)]
theorem gluedOverlapGraph_snd (i j : D.J) :
    gluedOverlapGraph D s i j ≫ pullback.snd _ _ = D.t i j ≫ D.f j i := by
  simp only [gluedOverlapGraph, pullback.lift_snd]

private theorem overlap_isPullback (i j : D.J) :
    IsPullback (D.f i j ≫ D.ι i) (gluedOverlapGraph D s i j) (pullback.diagonal s)
      (pullback.map (D.ι i ≫ s) (D.ι j ≫ s) s s
        (D.ι i) (D.ι j) (𝟙 S) (by simp) (by simp)) := by
  have hV : IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) :=
    IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)
  refine (pullback_map_diagonal_isPullback (D.ι i) (D.ι j) s).of_iso'
    hV.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id, Category.assoc] using
      congrArg (fun f => f ≫ D.ι i) hV.isoPullback_hom_fst
  · apply pullback.hom_ext
    · simp [pullback.map, hV.isoPullback_hom_fst]
    · simp [pullback.map, hV.isoPullback_hom_snd]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- A glued scheme is separated over its base when all overlap graphs are closed immersions. -/
theorem separated_of_glued_graphs
    (H : ∀ i j, IsClosedImmersion (gluedOverlapGraph D s i j)) : IsSeparated s := by
  constructor
  apply IsZariskiLocalAtTarget.of_openCover
    (P := @IsClosedImmersion) (Scheme.Pullback.openCoverOfLeftRight D.openCover D.openCover s s)
  rintro ⟨i, j⟩
  change IsClosedImmersion (pullback.snd (pullback.diagonal s)
    (pullback.map (D.ι i ≫ s) (D.ι j ≫ s) s s
      (D.ι i) (D.ι j) (𝟙 S) (by simp) (by simp)))
  have hgraph := H i j
  let h := overlap_isPullback D s i j
  rw [← h.isoPullback_inv_snd]
  exact inferInstance

end GroupActions
