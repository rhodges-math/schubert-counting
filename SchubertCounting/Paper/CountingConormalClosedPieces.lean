module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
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

/-! # Closed affine pieces that agree on overlaps define a global closed subscheme -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {X : Scheme.{u}} (U : X.OpenCover) [Finite U.I₀]
variable {Z : U.I₀ → Scheme.{u}} (iZ : ∀ i, Z i ⟶ U.X i)
variable [∀ i, IsClosedImmersion (iZ i)]

/-- The ideal vanishing on all the closed pieces mapped into the ambient scheme. -/
def closedPiecesIdeal : X.IdealSheafData :=
  ⨅ i, (iZ i ≫ U.f i).ker

private theorem idealSheaf_comap_iInf_of_open {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {J : Type*} [Finite J] (I : J → X.IdealSheafData) :
    (⨅ j, I j).comap f = ⨅ j, (I j).comap f := by
  apply Scheme.IdealSheafData.ext
  funext V
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ideal_iInf,
    iInf_apply, Ideal.comap_iInf]

omit [Finite U.I₀] [∀ i, IsClosedImmersion (iZ i)] in
private theorem ker_ambient_piece_pullback (i j : U.I₀) [QuasiCompact (iZ j ≫ U.f j)] :
    (pullback.fst (U.f i) (iZ j ≫ U.f j)).ker = (iZ j ≫ U.f j).ker.comap (U.f i) := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _
    (IsPullback.of_hasPullback _ _) V

omit [∀ i, IsClosedImmersion (iZ i)] in
/-- When the other pieces restricted to a chart factor through its prescribed closed
subscheme, the ideal agrees there with that closed subscheme's defining ideal. -/
theorem closedPiecesIdeal_comap (hQc : ∀ i, QuasiCompact (iZ i ≫ U.f i))
    (hAgree : ∀ i j, ∃ t : pullback (U.f i) (iZ j ≫ U.f j) ⟶ Z i,
      t ≫ iZ i = pullback.fst (U.f i) (iZ j ≫ U.f j)) (i : U.I₀) :
    (closedPiecesIdeal U iZ).comap (U.f i) = (iZ i).ker := by
  apply le_antisymm
  · have h := Scheme.IdealSheafData.comap_mono (U.f i)
      (iInf_le (fun j => (iZ j ≫ U.f j).ker) i)
    exact h.trans
        (by rw [← Scheme.IdealSheafData.map_ker]; exact Scheme.IdealSheafData.comap_map_le _ _)
  · rw [closedPiecesIdeal, idealSheaf_comap_iInf_of_open, le_iInf_iff]
    intro j
    let : QuasiCompact (iZ j ≫ U.f j) := hQc j
    obtain ⟨t, ht⟩ := hAgree i j
    rw [← ker_ambient_piece_pullback U iZ i j, ← ht]
    exact t.le_ker_comp (iZ i)

/-- The map of a closed piece into the closed subscheme defined by their common ideal. -/
def closedPiecesChart (i : U.I₀) : Z i ⟶ (closedPiecesIdeal U iZ).subscheme :=
  IsClosedImmersion.lift (closedPiecesIdeal U iZ).subschemeι (iZ i ≫ U.f i) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact iInf_le _ i)

omit [Finite U.I₀] [∀ i, IsClosedImmersion (iZ i)] in
/-- A closed piece followed by the closed subscheme of the pieces is the piece in the ambient
scheme. -/
@[reassoc]
theorem closedPiecesChart_ι (i : U.I₀) :
    closedPiecesChart U iZ i ≫ (closedPiecesIdeal U iZ).subschemeι = iZ i ≫ U.f i :=
  IsClosedImmersion.lift_fac _ _ _

/-- If the pieces agree on overlaps, each piece is the pullback of the closed subscheme along its
chart. -/
theorem closedPiecesChart_isPullback (hQc : ∀ i, QuasiCompact (iZ i ≫ U.f i))
    (hAgree : ∀ i j, ∃ t : pullback (U.f i) (iZ j ≫ U.f j) ⟶ Z i,
      t ≫ iZ i = pullback.fst (U.f i) (iZ j ≫ U.f j)) (i : U.I₀) :
    IsPullback (iZ i) (closedPiecesChart U iZ i) (U.f i) (closedPiecesIdeal U iZ).subschemeι :=
  isPullback_of_isClosedImmersion (iZ i) (closedPiecesIdeal U iZ).subschemeι _
    (U.f i) (closedPiecesChart_ι U iZ i).symm (by
      rw [Scheme.IdealSheafData.ker_subschemeι, closedPiecesIdeal_comap U iZ hQc hAgree])

/-- If the pieces agree on overlaps, every point of the closed subscheme lies in some piece. -/
theorem exists_mem_closedPiecesChart (hQc : ∀ i, QuasiCompact (iZ i ≫ U.f i))
    (hAgree : ∀ i j, ∃ t : pullback (U.f i) (iZ j ≫ U.f j) ⟶ Z i,
      t ≫ iZ i = pullback.fst (U.f i) (iZ j ≫ U.f j))
    (z : (closedPiecesIdeal U iZ).subscheme) :
    ∃ i, z ∈ Set.range (closedPiecesChart U iZ i) := by
  obtain ⟨i, y, hy⟩ := U.exists_eq ((closedPiecesIdeal U iZ).subschemeι z)
  let e := (closedPiecesChart_isPullback U iZ hQc hAgree i).isoPullback
  obtain ⟨q, _, hq⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
  exact ⟨i, e.inv q, by simpa [← Scheme.Hom.comp_apply, e] using hq⟩

end

end Counting
