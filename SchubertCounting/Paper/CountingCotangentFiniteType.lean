module

public import SchubertCounting.Paper.CountingCotangentScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Finite type of the cotangent projection -/

@[expose] public section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace Counting

noncomputable section

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- The cotangent algebra of a smooth affine is finitely generated over the base. -/
theorem affineCotangent_finiteType : Algebra.FiniteType A (AffineCotangentRing k A) := by
  classical
  let M := Module.Dual A Ω[A⁄k]
  let j : M →ₗ[A] AffineCotangentRing k A := SymmetricAlgebra.ι A M
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let G := s.image j
  let S := Algebra.adjoin A (G : Set (AffineCotangentRing k A))
  refine ⟨⟨G, top_unique ?_⟩⟩
  have hspan : Submodule.span A (s : Set M) ≤ S.toSubmodule.comap j := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Algebra.subset_adjoin (Finset.mem_image_of_mem j hv)
  have hj (v : M) : j v ∈ S := by
    apply hspan
    rw [hs]
    exact Submodule.mem_top
  have hall (y : AffineCotangentRing k A) : y ∈ S := by
    induction y using SymmetricAlgebra.induction with
    | algebraMap a => exact S.algebraMap_mem a
    | ι v => exact hj v
    | mul a b ha hb => exact S.mul_mem ha hb
    | add a b ha hb => exact S.add_mem ha hb
  exact fun y _ => hall y

variable {k} {X : Scheme.{u}}

/-- The cotangent projection is locally of finite type. -/
instance cotangentProjection_locallyOfFiniteType (f : X ⟶ Spec (.of k)) [Smooth f] :
    LocallyOfFiniteType (cotangentProjection f) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
      (Q := RingHom.FiniteType)
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{u})
    (f := cotangentProjection f) (cotangentOpenCover f) ?_
  intro i
  change X.directedAffineCover.I₀ at i
  change LocallyOfFiniteType (cotangentAffineInclusion f i ≫ cotangentProjection f)
  rw [← (cotangentAffineInclusion_isPullback f i).w]
  let := cotangentOpenAlgebra f i
  have := cotangentOpenAlgebra_smooth f i
  have := affineCotangent_finiteType k (cotangentOpenRing i)
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap (cotangentOpenRing i) (cotangentChartRing f i)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  unfold cotangentAffineProjection
  rw [Category.assoc]
  change LocallyOfFiniteType (Spec.map
    (CommRingCat.ofHom (algebraMap (cotangentOpenRing i) (cotangentChartRing f i))) ≫
      cotangentBaseInclusion i)
  have : IsOpenImmersion (cotangentBaseInclusion i) :=
    instIsOpenImmersionCotangentBaseInclusion i
  have : LocallyOfFiniteType (cotangentBaseInclusion i) := locallyOfFiniteType_of_isOpenImmersion _
  exact locallyOfFiniteType_comp _ _

end

end Counting
