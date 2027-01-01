module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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

/-! # Scheme images restricted to a chart containing the whole morphism -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {S X U Y : Scheme.{u}}

/-- When a diagram factors through an open chart, the kernel of that morphism
restricts to the kernel of its chart factor. -/
theorem open_chart_ker_comap (c : X ⟶ U) (j : U ⟶ Y) [IsOpenImmersion j]
    [QuasiCompact (c ≫ j)] : (c ≫ j).ker.comap j = c.ker := by
  let f := c ≫ j
  let I := f.ker
  have himage : Set.range f ⊆ Set.range j := by
    rintro y ⟨x, rfl⟩
    exact ⟨c x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  have hc : IsOpenImmersion.lift j f himage = c := by
    apply (cancel_mono j).mp
    exact IsOpenImmersion.lift_fac j f himage
  have hchart : IsPullback c (𝟙 _) j f := by
    rw [← hc]
    exact IsOpenImmersion.isPullback_lift_id f j himage
  let g := pullback.fst j I.subschemeι
  let k := pullback.snd j I.subschemeι
  have hbase : IsPullback g k j I.subschemeι := IsPullback.of_hasPullback _ _
  apply Scheme.IdealSheafData.ext
  funext W
  change g.ker.ideal W = c.ker.ideal W
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion I.subschemeι g k j hbase,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f c (𝟙 _) j hchart,
    Scheme.IdealSheafData.ker_subschemeι]

/-- If a scheme map is a closed immersion on its open chart, then on that open
chart every point of its scheme image already lifts to the source. -/
theorem factor_open_chart_image (c : X ⟶ U) (j : U ⟶ Y) [IsOpenImmersion j]
    [IsClosedImmersion c] [QuasiCompact (c ≫ j)]
    (p : S ⟶ U) (q : S ⟶ (c ≫ j).image)
    (h : p ≫ j = q ≫ (c ≫ j).imageι) :
    ∃ a : S ⟶ X, a ≫ c = p := by
  let f := c ≫ j
  let I := f.ker
  let g := pullback.fst j I.subschemeι
  let k := pullback.snd j I.subschemeι
  let p' := pullback.lift p q h
  have hC : g.ker = c.ker := open_chart_ker_comap c j
  let _ : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (pullback.fst j I.subschemeι))
  let a := IsClosedImmersion.lift c g hC.ge
  have ha : a ≫ c = g := IsClosedImmersion.lift_fac c g hC.ge
  exact ⟨p' ≫ a, (Category.assoc _ _ _).trans (ha ▸ pullback.lift_fst p q h)⟩

end Counting
