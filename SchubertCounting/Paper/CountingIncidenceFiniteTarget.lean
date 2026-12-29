import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Ring

/-! # Monomorphisms onto finite reduced schemes over an algebraically closed field -/

namespace Counting

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [Module.Finite K R] [_root_.IsReduced R]

/-- A finite reduced algebra over an algebraically closed field splits as a
product of copies of that field, one for each maximal ideal. -/
def finiteReducedAlgEquivPi : R ≃ₐ[K] (MaximalSpectrum R → K) := by
  classical
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  let e (m : MaximalSpectrum R) : (R ⧸ m.asIdeal) ≃ₐ[K] K := by
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact (AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ((IsArtinianRing.equivPi R).restrictScalars K).trans (AlgEquiv.piCongrRight e)

variable {X Y : Scheme}

/-- A monomorphism from an affine scheme onto all field-valued points of a
finite reduced scheme over an algebraically closed field is an isomorphism. -/
theorem isIso_of_mono_finite_reduced_fieldPoints (f : X ⟶ Y) [IsAffine X] [Mono f]
    (y : Y ⟶ Spec (.of K)) [IsFinite y] [AlgebraicGeometry.IsReduced Y]
    (h : ∀ p : Spec (.of K) ⟶ Y, p ≫ y = 𝟙 _ →
      ∃ q : Spec (.of K) ⟶ X, q ≫ f = p) : IsIso f := by
  let : IsAffine Y := isAffine_of_isAffineHom y
  let R := Γ(Y, ⊤)
  let base := Y.isoSpec.inv ≫ y
  obtain ⟨r, hr⟩ := Spec.map_surjective base
  let : Algebra K R := r.hom.toAlgebra
  have hrMap : Spec.map (CommRingCat.ofHom (algebraMap K R)) = base := hr
  let : IsFinite (Spec.map r) := by
    rw [hr]
    exact inferInstanceAs (IsFinite (Y.isoSpec.inv ≫ y))
  let : Module.Finite K R := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff r).mp ‹_›)
  let : AlgebraicGeometry.IsReduced (Spec R) := isReduced_of_isOpenImmersion Y.isoSpec.inv
  let : _root_.IsReduced R := (affine_isReduced_iff R).mp ‹_›
  let D := MaximalSpectrum R → K
  let a : R ≃ₐ[K] D := finiteReducedAlgEquivPi
  let E : Spec (.of D) ≅ Y :=
    (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op).trans Y.isoSpec.symm
  have hBase : E.hom ≫ y = Spec.map (CommRingCat.ofHom (algebraMap K D)) := by
    change (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Y.isoSpec.inv) ≫ y = _
    rw [Category.assoc]
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ base = _
    rw [← hrMap, ← Spec.map_comp]
    congr 1
    ext x
    exact congrFun (a.commutes x) _
  let rings (_ : MaximalSpectrum R) := CommRingCat.of K
  let p (m : MaximalSpectrum R) := pointsPi rings Y E.hom m
  have hp (m : MaximalSpectrum R) : p m ≫ y = 𝟙 _ := by
    change (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : MaximalSpectrum R => K) m)) ≫
      E.hom) ≫ y = _
    rw [Category.assoc, hBase, ← Spec.map_comp, ← Spec.map_id]
    congr 1
  choose q hq using fun m => h (p m) (hp m)
  obtain ⟨g, hg⟩ := pointsPi_surjective_of_isAffine rings X q
  have hgE : g ≫ f = E.hom := by
    apply pointsPi_injective rings Y
    funext m
    rw [pointsPi, ← Category.assoc]
    change pointsPi rings X g m ≫ f = p m
    rw [hg, hq]
  let j := E.inv ≫ g
  have hj : j ≫ f = 𝟙 _ := by rw [Category.assoc, hgE, E.inv_hom_id]
  exact IsIso.mk'
      ⟨j, hj, (cancel_mono f).mp (by rw [Category.assoc, hj, Category.comp_id, Category.id_comp])⟩

end

end Counting
