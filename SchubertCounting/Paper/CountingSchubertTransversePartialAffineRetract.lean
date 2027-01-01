module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.MvPolynomial.Eval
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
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

/-! # Reading back an affine space map from global coordinate functions -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory
universe u
variable {R : Type u} [CommRing R] {σ : Type}
variable {U : Scheme.{u}}

/-- A map from affine space whose coordinate functions extend to the target
admits a retraction over the coefficient base. -/
theorem affine_space_retract_from_sections
    (f : Spec (.of (MvPolynomial σ R)) ⟶ U) (b : U ⟶ Spec (.of R))
    (hbase : f ≫ b = Spec.map (CommRingCat.ofHom MvPolynomial.C))
    (x : σ → Γ(U, ⊤))
    (hx : ∀ i, (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial σ R))).hom
      (f.appTop (x i)) = MvPolynomial.X i) :
    ∃ r : U ⟶ Spec (.of (MvPolynomial σ R)),
      r ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = b ∧ f ≫ r = 𝟙 _ := by
  let P := CommRingCat.of (MvPolynomial σ R)
  let k : CommRingCat.of R ⟶ P := CommRingCat.ofHom MvPolynomial.C
  let j : CommRingCat.of R ⟶ Γ(U, ⊤) := (Scheme.ΓSpecIso _).inv ≫ b.appTop
  let ev : P ⟶ Γ(U, ⊤) := CommRingCat.ofHom (MvPolynomial.eval₂Hom j.hom x)
  let r : U ⟶ Spec P := U.toSpecΓ ≫ Spec.map ev
  have hk : k ≫ ev = j := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have hj : j ≫ f.appTop ≫ (Scheme.ΓSpecIso P).hom = k := by
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ b.appTop) ≫
      f.appTop ≫ (Scheme.ΓSpecIso P).hom = k
    rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hbase, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  have he : ev ≫ f.appTop ≫ (Scheme.ΓSpecIso P).hom = 𝟙 P := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change (Scheme.ΓSpecIso P).hom (f.appTop (MvPolynomial.eval₂Hom j.hom x (MvPolynomial.C a))) =
        MvPolynomial.C a
      rw [MvPolynomial.eval₂Hom_C]
      exact congr($hj a)
    · intro i
      change (Scheme.ΓSpecIso P).hom (f.appTop (MvPolynomial.eval₂Hom j.hom x (MvPolynomial.X i))) =
        MvPolynomial.X i
      rw [MvPolynomial.eval₂Hom_X']
      exact hx i
  refine ⟨r, ?_, ?_⟩
  · change (U.toSpecΓ ≫ Spec.map ev) ≫ Spec.map k = b
    rw [Category.assoc, ← Spec.map_comp, hk]
    change U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ b.appTop) = b
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · change f ≫ U.toSpecΓ ≫ Spec.map ev = 𝟙 _
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, Category.assoc, he, Spec.map_id]

end Counting
