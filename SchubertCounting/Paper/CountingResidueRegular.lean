module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-! # Freeness from a regular sequence in the special fiber -/

@[expose] public section

namespace Counting

open IsLocalRing RingTheory.Sequence TensorProduct

variable {A S : Type*} [CommRing A] [CommRing S]

/-- A regular sequence after reduction generates an ideal whose intersection with the
reduction kernel is the product with the kernel. -/
theorem ofList_inf_ker_eq_mul_of_regular (φ : A →+* S) (hs : Function.Surjective φ)
    (f : List A) (hf : IsWeaklyRegular S (f.map φ)) :
    Ideal.ofList f ⊓ RingHom.ker φ = Ideal.ofList f * RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.mul_le_inf
  induction f using List.reverseRecOn with
  | nil => simp
  | append_singleton f a ih =>
    let I := Ideal.ofList f
    let J := I.map φ
    let N := RingHom.ker φ
    have hSeq : IsWeaklyRegular S (f.map φ ++ [φ a]) := by simpa using hf
    obtain ⟨hf', hlast⟩ := (isWeaklyRegular_append_iff S _ _).mp hSeq
    have hreg := (isWeaklyRegular_singleton_iff _ _).mp hlast
    have hJ : (Ideal.ofList (f.map φ) • (⊤ : Submodule S S)) = J := by
      rw [← Ideal.map_ofList, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [hJ] at hreg
    simp only [Ideal.ofList_append, Ideal.ofList_singleton]
    change (I ⊔ Ideal.span {a}) ⊓ N ≤ (I ⊔ Ideal.span {a}) * N
    intro x hx
    obtain ⟨y, hy, z, hz, hxy⟩ := Submodule.mem_sup.mp (show x ∈ I ⊔ Ideal.span {a} from hx.1)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hzK : φ y + φ b * φ a = 0 := by
      rw [← map_mul, ← map_add, hxy]
      exact hx.2
    have hProd : φ a * φ b ∈ J := by
      rw [mul_comm, eq_neg_of_add_eq_zero_right hzK]
      exact J.neg_mem (Ideal.mem_map_of_mem _ hy)
    have hbQ : Ideal.Quotient.mk J (φ b) = 0 := by
      apply hreg
      change φ a • Ideal.Quotient.mk J (φ b) = φ a • (0 : S ⧸ J)
      rw [smul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hProd
    have hbI : b ∈ I ⊔ N := by
      rw [← Ideal.comap_map_of_surjective' φ hs]
      change φ b ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem.mp hbQ
    obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hbI
    have hright : b₁ * a ∈ (I ⊔ Ideal.span {a}) * N := by
      rw [mul_comm b₁ a]
      have ha : a ∈ I ⊔ Ideal.span {a} := Submodule.mem_sup_right (Ideal.subset_span (by simp))
      exact Ideal.mul_mem_mul ha hb₁
    have hyb : y + b₀ * a ∈ I ⊓ N := by
      refine ⟨I.add_mem hy (I.mul_mem_right a hb₀), ?_⟩
      have he : y + b₀ * a = x - b₁ * a := by rw [← hxy]; ring
      rw [he]
      exact N.sub_mem hx.2 (N.mul_mem_right _ hb₁)
    rw [← hxy, add_mul, ← add_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mono_left le_sup_left (ih hf' hyb)) hright

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- A finitely presented quotient of a flat module is free if its kernel still embeds
after base change to the residue field. -/
theorem quotient_free_of_residue_intersection [Module.Flat R M] (I : Submodule R M)
    [Module.FinitePresentation R (M ⧸ I)]
    (h : ∀ x : I, (x : M) ∈ maximalIdeal R • (⊤ : Submodule R M) →
      x ∈ maximalIdeal R • (⊤ : Submodule R I)) :
    Module.Free R (M ⧸ I) := by
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  apply lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (LinearMap.exact_subtype_mkQ I) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ (maximalIdeal R)) (Submodule.mkQ_surjective _)
  · rw [← LinearMap.lTensor_inj_iff_rTensor_inj, injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R I (R ⧸ maximalIdeal R)
      Ideal.Quotient.mk_surjective t
    have hx : (x : M) ∈ maximalIdeal R • (⊤ : Submodule R M) := by
      rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
      exact ht
    have hx' := h x hx
    rwa [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker] at hx'
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

variable [Algebra R A]

/-- If the residual equations are a regular sequence, a finitely presented quotient of a
flat algebra is free over the local base ring. -/
theorem regular_residue_quotient_free [Module.Flat R A] (f : List A)
    [Module.FinitePresentation R (A ⧸ Ideal.ofList f)]
    (hf : IsWeaklyRegular (A ⧸ (maximalIdeal R).map (algebraMap R A))
      (f.map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R A))))) :
    Module.Free R (A ⧸ Ideal.ofList f) := by
  let I := Ideal.ofList f
  let N := (maximalIdeal R).map (algebraMap R A)
  let J := I.restrictScalars R
  let e := Submodule.Quotient.restrictScalarsEquiv R (I : Submodule A A)
  let _ := Module.FinitePresentation.of_equiv e.symm
  apply Module.Free.of_equiv' _ e
  apply quotient_free_of_residue_intersection
  intro x hx
  rw [Ideal.smul_top_eq_map] at hx
  have he := ofList_inf_ker_eq_mul_of_regular (Ideal.Quotient.mk N)
    Ideal.Quotient.mk_surjective f hf
  rw [Ideal.mk_ker, mul_comm, ← Ideal.smul_eq_mul] at he
  have hprod : (x : A) ∈ N • I := he ▸ ⟨x.property, hx⟩
  have hr : (x : A) ∈ (maximalIdeal R) • J := by
    rw [← Ideal.smul_restrictScalars]
    exact hprod
  rw [← Submodule.range_subtype (p := J), ← Submodule.map_top, ← Submodule.map_smul''] at hr
  obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hr
  rwa [show y = x from Subtype.ext heq] at hy

end Counting
