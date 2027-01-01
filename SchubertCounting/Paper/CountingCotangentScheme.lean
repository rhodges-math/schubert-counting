module

public import SchubertCounting.Paper.CountingCotangentMorphism
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.SModEq.Pointwise
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Extension.Cotangent.Free
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.Unramified.Pi

/-! # The cotangent scheme of a smooth scheme -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Counting

noncomputable section

universe u

variable {k : Type u} [CommRing k] {X : Scheme.{u}}

/-- The directed affine open cover of the scheme `X`. -/
abbrev baseCover (X : Scheme.{u}) := X.directedAffineCover

/-- Every open of the directed affine cover is affine. -/
instance baseCoverAffine (i : (baseCover X).I₀) : IsAffine ((baseCover X).X i) :=
  (show X.affineOpens from i).property

/-- The ring of an affine open in the directed affine cover. -/
abbrev cotangentOpenRing (i : (baseCover X).I₀) : CommRingCat.{u} := Γ((baseCover X).X i, ⊤)

/-- The structure map from `k` to the ring of an affine open of the cover. -/
def baseStructure (f : X ⟶ Spec (.of k)) (i : (baseCover X).I₀) :
    CommRingCat.of k ⟶ cotangentOpenRing i :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ ((baseCover X).f i ≫ f).appTop

/-- The base algebra on the ring of an affine open. -/
abbrev cotangentOpenAlgebra (f : X ⟶ Spec (.of k)) (i : (baseCover X).I₀) :
    Algebra k (cotangentOpenRing i) :=
  (baseStructure f i).hom.toAlgebra

/-- The coordinate ring of an affine open of a smooth scheme is smooth over `k`. -/
theorem cotangentOpenAlgebra_smooth (f : X ⟶ Spec (.of k)) [Smooth f] (i : (baseCover X).I₀) :
    letI := cotangentOpenAlgebra f i
    Algebra.Smooth k (cotangentOpenRing i) := by
  have h : Smooth ((baseCover X).f i ≫ f) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth) _ _ inferInstance
  have hs := HasRingHomProperty.appTop (P := @Smooth) _ h
  change RingHom.Smooth (baseStructure f i).hom
  rw [baseStructure, CommRingCat.hom_comp,
    (HasRingHomProperty.isLocal_ringHomProperty @Smooth).respectsIso.cancel_left_isIso]
  exact hs

/-- The restriction map from the ring of a larger affine open of the cover to a smaller one. -/
def baseTransition {i j : (baseCover X).I₀} (h : i ⟶ j) :
    cotangentOpenRing j ⟶ cotangentOpenRing i :=
  ((baseCover X).trans h).appTop

/-- Restriction between affine opens of the cover is compatible with the structure maps from `k`. -/
theorem baseTransition_base (f : X ⟶ Spec (.of k))
    {i j : (baseCover X).I₀} (h : i ⟶ j) :
    (baseTransition h).hom.comp (baseStructure f j).hom = (baseStructure f i).hom := by
  rw [← CommRingCat.hom_comp, baseStructure, Category.assoc, baseTransition,
    ← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.Cover.trans_map]
  rfl

/-- Restriction between affine opens of the cover is formally étale. -/
theorem baseTransition_etale {i j : (baseCover X).I₀} (h : i ⟶ j) :
    (baseTransition h).hom.FormallyEtale := by
  have he : RingHom.Etale (baseTransition h).hom :=
    HasRingHomProperty.appTop (P := @Etale) ((baseCover X).trans h) inferInstance
  change @Algebra.FormallyEtale (cotangentOpenRing j) (cotangentOpenRing i) _ _
    (baseTransition h).hom.toAlgebra
  have : @Algebra.Etale (cotangentOpenRing j) (cotangentOpenRing i) _ _
    (baseTransition h).hom.toAlgebra := he
  infer_instance

/-- The affine coordinate ring above an open of the base. -/
abbrev cotangentChartRing (f : X ⟶ Spec (.of k)) (i : (baseCover X).I₀) : Type u :=
  letI := cotangentOpenAlgebra f i
  AffineCotangentRing k (cotangentOpenRing i)

/-- The map of affine cotangent rings induced by restriction between affine opens of the cover. -/
def cotangentRingTransition (f : X ⟶ Spec (.of k))
    {i j : (baseCover X).I₀} (h : i ⟶ j) : cotangentChartRing f j →+* cotangentChartRing f i :=
  letI := cotangentOpenAlgebra f i
  letI := cotangentOpenAlgebra f j
  affineCotangentMapOf (baseTransition h).hom (baseTransition_base f h) (baseTransition_etale h)

private theorem cotangentRingTransition_id (f : X ⟶ Spec (.of k)) (i : (baseCover X).I₀) :
    cotangentRingTransition f (𝟙 i) = RingHom.id (cotangentChartRing f i) := by
  let := cotangentOpenAlgebra f i
  have hi : (baseTransition (𝟙 i)).hom = RingHom.id (cotangentOpenRing i) := by
    simp [baseTransition]
  suffices ∀ (φ : cotangentOpenRing i →+* cotangentOpenRing i),
      φ = RingHom.id _ → ∀ (hb : φ.comp (algebraMap k _) = algebraMap k _) (he : φ.FormallyEtale),
      affineCotangentMapOf φ hb he = RingHom.id (cotangentChartRing f i) from this _ hi _ _
  intro φ hφ hb he
  subst φ
  exact affineCotangentMapOf_id hb he

private theorem cotangentRingTransition_comp (f : X ⟶ Spec (.of k))
    {i j l : (baseCover X).I₀} (g : i ⟶ j) (h : j ⟶ l) :
    cotangentRingTransition f (g ≫ h) =
      (cotangentRingTransition f g).comp (cotangentRingTransition f h) := by
  let := cotangentOpenAlgebra f i
  let := cotangentOpenAlgebra f j
  let := cotangentOpenAlgebra f l
  have hc : (baseTransition (g ≫ h)).hom = (baseTransition g).hom.comp (baseTransition h).hom := by
    rw [baseTransition, Scheme.Cover.trans_comp, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    rfl
  suffices ∀ (φ : cotangentOpenRing l →+* cotangentOpenRing i), φ =
      (baseTransition g).hom.comp (baseTransition h).hom →
      ∀ (hb : φ.comp (algebraMap k _) = algebraMap k _) (he : φ.FormallyEtale),
        affineCotangentMapOf φ hb he =
          (cotangentRingTransition f g).comp (cotangentRingTransition f h) from this _ hc _ _
  intro φ hφ hb he
  subst φ
  exact (affineCotangentMapOf_comp _ _ (baseTransition_base f h) (baseTransition_base f g)
    hb (baseTransition_etale h) (baseTransition_etale g) he).symm

/-- The functor sending each affine open of the cover to the spectrum of its affine cotangent
ring. -/
def cotangentAffineFunctor (f : X ⟶ Spec (.of k)) : (baseCover X).I₀ ⥤ Scheme.{u} where
  obj i := Spec (.of (cotangentChartRing f i))
  map h := Spec.map (CommRingCat.ofHom (cotangentRingTransition f h))
  map_id i := by rw [cotangentRingTransition_id]; exact Spec.map_id _
  map_comp {i j l} g h := by
    rw [cotangentRingTransition_comp, CommRingCat.ofHom_comp, Spec.map_comp]

/-- The affine cotangent projection above an open of the base. -/
def cotangentAffineProjection (f : X ⟶ Spec (.of k)) (i : (baseCover X).I₀) :
    Spec (.of (cotangentChartRing f i)) ⟶ (baseCover X).X i :=
  Spec.map (CommRingCat.ofHom (algebraMap (cotangentOpenRing i) (cotangentChartRing f i))) ≫
    ((baseCover X).X i).isoSpec.inv

/-- For a smooth scheme, the affine cotangent bundle over a smaller open of the cover is the
pullback of the one over a larger open. -/
theorem cotangentAffineTransition_isPullback (f : X ⟶ Spec (.of k)) [Smooth f]
    {i j : (baseCover X).I₀} (h : i ⟶ j) :
    IsPullback (cotangentAffineProjection f i) ((cotangentAffineFunctor f).map h)
      ((baseCover X).trans h) (cotangentAffineProjection f j) := by
  let := cotangentOpenAlgebra f i
  let := cotangentOpenAlgebra f j
  have := cotangentOpenAlgebra_smooth f j
  have hp := affineCotangentOf_isPullback (baseTransition h).hom
    (baseTransition_base f h) (baseTransition_etale h)
  refine hp.of_iso (Iso.refl _) ((baseCover X).X i).isoSpec.symm
    (Iso.refl _) ((baseCover X).X j).isoSpec.symm ?_ ?_ ?_ ?_
  · simp [cotangentAffineProjection]
  · simp [cotangentAffineFunctor, cotangentRingTransition]
  · exact Scheme.isoSpec_inv_naturality ((baseCover X).trans h)
  · change cotangentAffineProjection f j =
      𝟙 (Spec (.of (cotangentChartRing f j))) ≫ cotangentAffineProjection f j
    exact (Category.id_comp _).symm

/-- The relative gluing data of the affine cotangent bundles over the directed affine cover. -/
def cotangentGluing (f : X ⟶ Spec (.of k)) [Smooth f] :
    (baseCover X).RelativeGluingData where
  functor := cotangentAffineFunctor f
  natTrans :=
    { app := cotangentAffineProjection f
      naturality := fun _ _ h => (cotangentAffineTransition_isPullback f h).flip.w }
  equifibered := fun _ _ h => (cotangentAffineTransition_isPullback f h).flip

/-- The scheme obtained by gluing the affine cotangent bundles. -/
def cotangentScheme (f : X ⟶ Spec (.of k)) [Smooth f] : Scheme.{u} :=
  (cotangentGluing f).glued

/-- The projection from the cotangent scheme to its smooth base. -/
def cotangentProjection (f : X ⟶ Spec (.of k)) [Smooth f] : cotangentScheme f ⟶ X :=
  (cotangentGluing f).toBase

/-- The affine cover of the cotangent scheme. -/
def cotangentOpenCover (f : X ⟶ Spec (.of k)) [Smooth f] : (cotangentScheme f).OpenCover :=
  (cotangentGluing f).cover

/-- The open chart of the cotangent scheme above an affine open of the base. -/
def cotangentAffineInclusion (f : X ⟶ Spec (.of k)) [Smooth f] (i : (baseCover X).I₀) :
    Spec (.of (cotangentChartRing f i)) ⟶ cotangentScheme f :=
  colimit.ι (cotangentGluing f).functor i

/-- The cotangent chart above an affine open is an open immersion. -/
instance (f : X ⟶ Spec (.of k)) [Smooth f] (i : (baseCover X).I₀) :
    IsOpenImmersion (cotangentAffineInclusion f i) :=
  (cotangentOpenCover f).map_prop i

/-- Each glued chart is exactly the inverse image of its affine base open. -/
theorem cotangentAffineInclusion_isPullback (f : X ⟶ Spec (.of k)) [Smooth f]
    (i : (baseCover X).I₀) :
    IsPullback (cotangentAffineProjection f i) (cotangentAffineInclusion f i)
      ((baseCover X).f i) (cotangentProjection f) :=
  (cotangentGluing f).isPullback_natTrans_ι_toBase i

/-- The chart above an affine open is the inverse image of that open. -/
theorem range_cotangentAffineInclusion (f : X ⟶ Spec (.of k)) [Smooth f]
    (i : (baseCover X).I₀) :
    Set.range (cotangentAffineInclusion f i) =
      cotangentProjection f ⁻¹' Set.range ((baseCover X).f i) :=
  ((cotangentGluing f).preimage_toBase_eq_range_ι i).symm

/-- The inclusion of an affine base chart written using its coordinate ring. -/
def cotangentBaseInclusion (i : (baseCover X).I₀) : Spec (cotangentOpenRing i) ⟶ X :=
  ((baseCover X).X i).isoSpec.inv ≫ (baseCover X).f i

/-- The inclusion of an affine base chart is an open immersion. -/
instance (i : (baseCover X).I₀) : IsOpenImmersion (cotangentBaseInclusion i) := by
  unfold cotangentBaseInclusion
  infer_instance
end

end Counting
