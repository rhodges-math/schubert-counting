module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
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

/-! # Global coordinate maps for morphisms to affine schemes over a field -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u
variable (k : Type u) [CommRing k]

/-- An affine scheme with the structure morphism of its coefficient algebra. -/
abbrev affineSchemeOver (A : Type u) [CommRing A] [Algebra k A] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The algebra on global sections given by the structure morphism. -/
@[instance_reducible] def overGlobalAlgebra (S : Over (Spec (CommRingCat.of k))) :
    Algebra k Γ(S.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ S.hom.appTop).hom.toAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable {S : Over (Spec (CommRingCat.of k))}

/-- A morphism to a relative spectrum gives a homomorphism into global sections. -/
def affineOverRead (f : S ⟶ affineSchemeOver k A) :
    let _ := overGlobalAlgebra k S
    A →ₐ[k] Γ(S.left, ⊤) := by
  let _ := overGlobalAlgebra k S
  let φ := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.left.appTop
  refine { toRingHom := φ.hom, commutes' := fun x => ?_ }
  have he : CommRingCat.ofHom (algebraMap k A) ≫ φ =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ S.hom.appTop := by
    change CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      f.left.appTop = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun h => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ h.appTop) (Over.w f)
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x

/-- A global algebra homomorphism determines a unique morphism to the relative spectrum. -/
def affineOverFromGlobal :
    let _ := overGlobalAlgebra k S
    (A →ₐ[k] Γ(S.left, ⊤)) → (S ⟶ affineSchemeOver k A) := by
  let _ := overGlobalAlgebra k S
  change (A →ₐ[k] Γ(S.left, ⊤)) → (S ⟶ affineSchemeOver k A)
  intro f
  let φ := CommRingCat.ofHom f.toRingHom
  let g := (ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of A))) φ.op
  have hg : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop = φ :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
  refine Over.homMk g (ext_to_Spec ?_)
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop = _
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, hg]
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

/-- Reading the morphism determined by a global homomorphism gives back the homomorphism. -/
theorem affineOverRead_fromGlobal :
    let _ := overGlobalAlgebra k S
    ∀ f : A →ₐ[k] Γ(S.left, ⊤), affineOverRead k (affineOverFromGlobal k f) = f := by
  let _ := overGlobalAlgebra k S
  change ∀ f : A →ₐ[k] Γ(S.left, ⊤), affineOverRead k (affineOverFromGlobal k f) = f
  intro f
  apply AlgHom.ext
  intro x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom f.toRingHom))) x

/-- A morphism to a relative spectrum is determined by its homomorphism into global sections. -/
theorem affineOverRead_injective : Function.Injective (@affineOverRead k _ A _ _ S) := by
  intro f g he
  apply Over.OverMorphism.ext
  apply ext_to_Spec
  exact CommRingCat.hom_ext (RingHom.ext (fun x => DFunLike.congr_fun he x))

/-- The relative spectrum map of an algebra homomorphism. -/
def affineOverSpecMap (f : A →ₐ[k] B) : affineSchemeOver k B ⟶ affineSchemeOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes)))

/-- Reading commutes with composition by the spectrum of an algebra homomorphism. -/
theorem affineOverRead_comp_specMap (f : A →ₐ[k] B) (g : S ⟶ affineSchemeOver k B) :
    let _ := overGlobalAlgebra k S
    affineOverRead k (g ≫ affineOverSpecMap k f) = (affineOverRead k g).comp f := by
  let _ := overGlobalAlgebra k S
  apply AlgHom.ext
  intro x
  have he : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (g ≫ affineOverSpecMap k f).left.appTop =
      CommRingCat.ofHom f.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ g.left.appTop := by
    change (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (g.left ≫ Spec.map (CommRingCat.ofHom f.toRingHom)).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x

end

end Counting
