import SchubertCounting.Paper.CountingCotangentTransition
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Pullback of affine cotangent bundles -/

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
