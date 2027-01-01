module

public import SchubertCounting.Paper.CountingCotangentTransition
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Group.Ext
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
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology

/-! # Pullback of affine cotangent bundles -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Counting

noncomputable section

universe u

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] [Algebra.Smooth k A]

/-- The cotangent transition and the coefficient map form a ring pushout. -/
theorem affineCotangent_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A (AffineCotangentRing k A)))
      (CommRingCat.ofHom (algebraMap B (AffineCotangentRing k B)))
      (CommRingCat.ofHom (affineCotangentMap k A B)) := by
  let e := (affineCotangentBaseChangeEquiv k A B).toRingEquiv.toCommRingCatIso
  refine (CommRingCat.isPushout_tensorProduct A B (AffineCotangentRing k A)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact affineCotangentBaseChangeEquiv_tmul_one k A B b
  · apply CommRingCat.hom_ext
    exact cotangentBaseChangeEquiv_includeRight k A B

/-- The affine cotangent bundle pulls back to the cotangent bundle of a
formally étale chart. -/
theorem affineCotangent_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap B (AffineCotangentRing k B))))
      (Spec.map (CommRingCat.ofHom (affineCotangentMap k A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCotangentRing k A)))) := by
  have : Scheme.Spec.IsRightAdjoint := ΓSpec.adjunction.isRightAdjoint
  exact Scheme.Spec.map_isPullback (affineCotangent_isPushout k A B).op.flip

end

end Counting
