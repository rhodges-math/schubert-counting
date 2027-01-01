module

public import SchubertCounting.Paper.CountingSchubertTransverseBoundary
public import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange
public import SchubertCounting.FlagVarieties.Flag.Proper

/-! # Translated Schubert intersections as proper closed subschemes -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations FlagVarieties.Foundations.QuotientCharts

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)

private theorem constant_glPoint_base (G : Mat K) (hG : IsUnit G.det) :
    GLScheme.point K n (glPointOfMatrix K G hG) ≫ (GLOver K n).hom = 𝟙 _ := by
  change generalLinearGroupPoint K K n (glPointOfMatrix K G hG) ≫ _ = _
  rw [generalLinearGroupPoint_toSpec, Algebra.algebraMap_self,
    CommRingCat.ofHom_id, Spec.map_id]

/-- Left translation on the flag scheme by a fixed invertible scalar matrix. -/
noncomputable def flagMatrixTranslation (G : Mat K) (hG : IsUnit G.det) :
    FlagScheme K n ⟶ FlagScheme K n :=
  pullback.lift (FlagScheme.toSpec K n ≫ GLScheme.point K n (glPointOfMatrix K G hG))
    (𝟙 _) (by rw [Category.assoc, constant_glPoint_base, Category.comp_id, Category.id_comp]) ≫
      FlagScheme.action K n

private theorem flagMatrixTranslation_baseChange_glPoint {A : Type u} [CommRing A] [Algebra K A]
    (G : Mat K) (hG : IsUnit G.det) :
    Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ GLScheme.point K n (glPointOfMatrix K G hG) =
      GLScheme.point K n (glPointOfMatrix K (G.map (algebraMap K A))
        (isUnit_det_map (algebraMap K A) hG)) := by
  let k := glPointOfMatrix K G hG
  let f := Algebra.ofId K A
  have he : f.comp k = glPointOfMatrix K (G.map (algebraMap K A))
      (isUnit_det_map (algebraMap K A) hG) := by
    apply glCoord_algHom_ext
    rw [pointMatrix_comp K k f, pointMatrix_glPointOfMatrix, pointMatrix_glPointOfMatrix]
    rfl
  rw [← he]
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        (TauCeti.GeneralLinear.groupSchemeSpecIso K n).inv) =
    Spec.map (CommRingCat.ofHom (f.comp k).toRingHom) ≫
      (TauCeti.GeneralLinear.groupSchemeSpecIso K n).inv
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- Translating the ring-valued point of a frame multiplies that frame on the left. -/
theorem flagMatrixTranslation_point {A : Type u} [CommRing A] [Algebra K A]
    (G : Mat K) (hG : IsUnit G.det) (H : Mat A) (hH : IsUnit H.det) :
    FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ flagMatrixTranslation G hG =
      FlagScheme.ofRingFlag K (matrixFlag (G.map (algebraMap K A) * H)
        (by rw [Matrix.det_mul]; exact (isUnit_det_map (algebraMap K A) hG).mul hH)) := by
  let f := FlagScheme.ofRingFlag K (matrixFlag H hH)
  let G' := G.map (algebraMap K A)
  let hG' : IsUnit G'.det := isUnit_det_map (algebraMap K A) hG
  let k := glPointOfMatrix K G' hG'
  have hprod : f ≫ pullback.lift
      (FlagScheme.toSpec K n ≫ GLScheme.point K n (glPointOfMatrix K G hG)) (𝟙 _)
      (by rw [Category.assoc, constant_glPoint_base, Category.comp_id, Category.id_comp]) =
      pullback.lift (GLScheme.point K n k) f
        ((generalLinearGroupPoint_toSpec K A n k).trans (FlagScheme.ofRingFlag_toSpec _).symm) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, f, FlagScheme.ofRingFlag_toSpec_assoc]
      exact flagMatrixTranslation_baseChange_glPoint G hG
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  change f ≫ _ = _
  rw [flagMatrixTranslation, ← Category.assoc, hprod, FlagScheme.action_point]
  apply congrArg (FlagScheme.ofRingFlag K)
  apply matrixFlag_transport
  change ⇑(Matrix.toLin' (GLScheme.pointMatrix K n k)) = _
  rw [pointMatrix_glPointOfMatrix]

variable {ι : Type*}

/-- The scheme-theoretic intersection of the Schubert closures translated by the
given reference matrices. Each ideal is pulled back by the inverse translation. -/
noncomputable def translatedSchubertIdeal (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (w : ι → Equiv.Perm (Fin n)) : (FlagScheme K n).IdealSheafData :=
  ⨆ a, (schubertVariety K n (w a)).comap
    (flagMatrixTranslation (G a)⁻¹ (Matrix.isUnit_nonsing_inv_det (G a) (hG a)))

/-- The common translated Schubert locus is proper over the field. -/
theorem translatedSchubert_isProper (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (w : ι → Equiv.Perm (Fin n)) :
    IsProper ((translatedSchubertIdeal G hG w).subschemeι ≫ FlagScheme.toSpec K n) :=
  inferInstance

/-- A point of the common translated locus factors through each closure in its own
reference coordinates. -/
theorem translatedSchubert_point_factors (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (w : ι → Equiv.Perm (Fin n)) (a : ι) {Y : Scheme.{u}}
    (y : Y ⟶ (translatedSchubertIdeal G hG w).subscheme) :
    ∃ z : Y ⟶ (schubertVariety K n (w a)).subscheme,
      z ≫ (schubertVariety K n (w a)).subschemeι =
        y ≫ (translatedSchubertIdeal G hG w).subschemeι ≫
          flagMatrixTranslation (G a)⁻¹ (Matrix.isUnit_nonsing_inv_det (G a) (hG a)) := by
  let I := translatedSchubertIdeal G hG w
  let J := schubertVariety K n (w a)
  let f := flagMatrixTranslation (G a)⁻¹ (Matrix.isUnit_nonsing_inv_det (G a) (hG a))
  have hle : J.comap f ≤ I := le_iSup (fun a =>
    (schubertVariety K n (w a)).comap
      (flagMatrixTranslation (G a)⁻¹ (Matrix.isUnit_nonsing_inv_det (G a) (hG a)))) a
  refine ⟨y ≫ Scheme.IdealSheafData.inclusion hle ≫ (J.comapIso f).hom ≫ pullback.snd _ _, ?_⟩
  simp only [Category.assoc]
  rw [← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc,
    Scheme.IdealSheafData.inclusion_subschemeι_assoc]

end Counting
