module

public import SchubertCounting.Paper.CountingSchubertTransversePartialProjection
public import SchubertCounting.Paper.CountingSchubertTransverseComplete

/-! # Partial Schubert orbit closures and their complete flag lifts -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties TopologicalSpace
open scoped Matrix

universe u

variable {K : Type u} [Field K] {n s : ℕ}
variable (d : Fin s → Fin (n + 1))
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- The partial Schubert ideal is the image of the complete Schubert ideal along
the morphism that retains the prescribed quotient ranks. -/
noncomputable def partialSchubertVariety (w : Equiv.Perm (Fin n)) :
    (partialFlagScheme K d).IdealSheafData :=
  (schubertVariety K n w).map (completeToPartialFlag K d)

/-- The complete Schubert closure translated by its reference frame. -/
noncomputable def translatedSchubertClosureIdeal (G : Mat) (hG : IsUnit G.det)
    (w : Equiv.Perm (Fin n)) : (FlagScheme K n).IdealSheafData :=
  (schubertVariety K n w).comap (flagMatrixTranslation G⁻¹ (Matrix.isUnit_nonsing_inv_det G hG))

/-- The translated partial Schubert closure, obtained by forgetting the
unretained steps of the corresponding translated complete closure. -/
noncomputable def translatedPartialSchubertClosureIdeal (G : Mat) (hG : IsUnit G.det)
    (w : Equiv.Perm (Fin n)) : (partialFlagScheme K d).IdealSheafData :=
  (translatedSchubertClosureIdeal G hG w).map (completeToPartialFlag K d)

/-- A finite collection of translated partial Schubert conditions cuts out a
closed overlap in the partial flag scheme. -/
noncomputable def translatedPartialSchubertIdeal {ι : Type*}
    (G : ι → Mat) (hG : ∀ a, IsUnit (G a).det) (w : ι → Equiv.Perm (Fin n)) :
    (partialFlagScheme K d).IdealSheafData :=
  ⨆ a, translatedPartialSchubertClosureIdeal d (G a) (hG a) (w a)

/-- The scheme-theoretic intersection of translated partial Schubert closures
is proper. -/
theorem translatedPartialSchubert_isProper {ι : Type*} (G : ι → Mat)
    (hG : ∀ a, IsUnit (G a).det) (w : ι → Equiv.Perm (Fin n)) :
    IsProper ((translatedPartialSchubertIdeal d G hG w).subschemeι ≫ partialFlagToSpec K d) :=
  inferInstance

variable [IsAlgClosed K]

/-- A rational point of a translated partial Schubert closure lifts to a rational
point of the translated complete Schubert closure. -/
theorem exists_complete_point_of_partial_support (G : Mat) (hG : IsUnit G.det)
    (w : Equiv.Perm (Fin n)) (q : Spec (.of K) ⟶ partialFlagScheme K d)
    (hq : q ≫ partialFlagToSpec K d = 𝟙 _)
    (hmem : q (IsLocalRing.closedPoint K)
      ∈ (translatedPartialSchubertClosureIdeal d G hG w).support) :
    ∃ p : Spec (.of K) ⟶ (translatedSchubertClosureIdeal G hG w).subscheme,
      p ≫ (translatedSchubertClosureIdeal G hG w).subschemeι ≫ completeToPartialFlag K d = q := by
  let I := translatedSchubertClosureIdeal G hG w
  let f := I.subschemeι ≫ completeToPartialFlag K d
  have hf : f ≫ partialFlagToSpec K d = I.subschemeι ≫ FlagScheme.toSpec K n := by
    rw [Category.assoc, completeToPartialFlag_toSpec]
  let _ : IsProper f := inferInstanceAs (IsProper (I.subschemeι ≫ completeToPartialFlag K d))
  have hclosed : IsClosed (Set.range f) :=
    f.isClosedMap.isClosed_range
  have himage : q (IsLocalRing.closedPoint K) ∈ Set.range f := by
    change q (IsLocalRing.closedPoint K) ∈ (f.ker.support : Set _) at hmem
    rwa [Scheme.Hom.support_ker, hclosed.closure_eq] at hmem
  obtain ⟨p, -, hp⟩ := exists_point_lift_of_mem_range
    (I.subschemeι ≫ FlagScheme.toSpec K n) (partialFlagToSpec K d) f hf q hq himage
  exact ⟨p, hp⟩

/-- A point in a partial Schubert closure lies in a projected cell with a
complete index weakly below the closure index. -/
theorem exists_partialSchubert_cell_bruhat_below (G : Mat) (hG : IsUnit G.det)
    (w : Equiv.Perm (Fin n)) (q : Spec (.of K) ⟶ partialFlagScheme K d)
    (hq : q ≫ partialFlagToSpec K d = 𝟙 _)
    (hmem : q (IsLocalRing.closedPoint K)
      ∈ (translatedPartialSchubertClosureIdeal d G hG w).support) :
    ∃ (v : Equiv.Perm (Fin n)) (H : Mat) (hH : IsUnit H.det),
      Schubert.FinPermutation.StrongBruhatLE v w ∧ InTranslatedSchubertCell G H hG hH v ∧
        FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d = q := by
  obtain ⟨p, hp⟩ := exists_complete_point_of_partial_support d G hG w q hq hmem
  let J := schubertVariety K n w
  let hGi := Matrix.isUnit_nonsing_inv_det G hG
  let r := flagMatrixTranslation G⁻¹ hGi
  let I := translatedSchubertClosureIdeal G hG w
  have hb : p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _ := by
    calc
      _ = (p ≫ I.subschemeι ≫ completeToPartialFlag K d) ≫ partialFlagToSpec K d := by
        simp only [Category.assoc, completeToPartialFlag_toSpec]
      _ = _ := (congrArg (fun f => f ≫ partialFlagToSpec K d) hp).trans hq
  obtain ⟨P, hpP⟩ := FlagScheme.exists_eq_ofRingFlag (p ≫ I.subschemeι)
    (by rw [Category.assoc, hb, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])
  obtain ⟨H, hH, hHP⟩ := SchubertIntersections.exists_matrixFlag_eq P
  have hP₀ : FlagScheme.ofRingFlag K (matrixFlag H hH) = p ≫ I.subschemeι :=
    (congrArg (FlagScheme.ofRingFlag K) hHP).trans hpP
  let p' : Spec (.of K) ⟶ (J.comap r).subscheme := p
  let z := p' ≫ (J.comapIso r).hom ≫ pullback.snd r J.subschemeι
  have hz : z ≫ J.subschemeι = p ≫ I.subschemeι ≫ r := by
    change (p' ≫ (J.comapIso r).hom ≫ pullback.snd r J.subschemeι) ≫ J.subschemeι =
      p' ≫ (J.comap r).subschemeι ≫ r
    simp only [Category.assoc]
    rw [← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  have hH' : IsUnit (G⁻¹ * H).det := by
    rw [Matrix.det_mul]
    exact hGi.mul hH
  have hz' : z ≫ J.subschemeι = FlagScheme.ofRingFlag K (matrixFlag (G⁻¹ * H) hH') := by
    rw [hz, ← Category.assoc, ← hP₀]
    exact (flagMatrixTranslation_point G⁻¹ hGi H hH).trans
      (congrArg (FlagScheme.ofRingFlag K) (matrixFlag_congr' (by ext i j; rfl)))
  have hm : FlagScheme.ofRingFlag K (matrixFlag (G⁻¹ * H) hH') (IsLocalRing.closedPoint K) ∈
      (J.support : Set _) := by
    rw [← hz', ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv, he⟩ := exists_relativePosition_of_translate G H
    ((Matrix.isUnit_iff_isUnit_det _).mpr hG) ((Matrix.isUnit_iff_isUnit_det _).mpr hH) w hm
  exact ⟨v, H, hH, hv, (schubert_relativePosition_iff_cell G H hG hH v).mp he,
    by rw [hP₀, Category.assoc]; exact hp⟩

end Counting
