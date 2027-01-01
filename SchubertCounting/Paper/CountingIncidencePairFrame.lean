module

public import SchubertCounting.Paper.CountingGenericCountScheme
public import SchubertCounting.Paper.CountingPerturbConjRich
public import SchubertCounting.Paper.CountingIndependenceMap
public import SchubertCounting.FlagVarieties.LineBundle.Model

/-! # Ring-valued pair frames in the normalized Richardson intersection -/

@[expose] public section

namespace Counting.Incidence

open AlgebraicGeometry CategoryTheory FlagVarieties Matrix BruhatIntervals.TypeA
open scoped Matrix

noncomputable section

variable {n : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))

private theorem upperBorelDet {b : Mat A} (hb : InUpperBorel b) : IsUnit b.det := by
  rw [Matrix.det_of_isUpperTriangular (show b.IsUpperTriangular from hb.1)]
  exact IsUnit.prod_univ_iff.mpr hb.2

private theorem ringUpperOrbit_mul_right {H b : Mat A} {d : Equiv.Perm (Fin n)}
    (hH : InUpperOrbit d H) (hb : InUpperBorel b) : InUpperOrbit d (H * b) := by
  obtain ⟨c, e, hc, he, rfl⟩ := hH
  exact ⟨c, e * b, hc, he.mul hb, Matrix.mul_assoc _ _ _⟩

/-- The flag of a ring-valued upper orbit frame factors through the Schubert scheme. -/
theorem upperOrbit_ringFlag_factors (d : Equiv.Perm (Fin n)) (H : Mat A) (hH : IsUnit H.det)
    (h : InUpperOrbit d H) :
    ∃ p : Spec (.of A) ⟶ (schubertVariety K n d).subscheme,
      p ≫ (schubertVariety K n d).subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  let k := borelPointOfMatrix K b (upperBorelDet hb) hb.1
  let f := schubertOrbitMap K n d
  refine ⟨Spec.map (CommRingCat.ofHom k.toRingHom) ≫ f.toImage, ?_⟩
  change (Spec.map (CommRingCat.ofHom k.toRingHom) ≫ f.toImage) ≫ f.imageι = _
  rw [Category.assoc, f.toImage_imageι]
  change Spec.map (CommRingCat.ofHom k.toRingHom) ≫ schubertOrbitMap K n d = _
  rw [schubertOrbitMap_point]
  have hFrame : (borelMatrix K n).map k * permMatrix n d = b * (permBlock d : Mat A) := by
    exact congrArg (fun b' : Mat A => b' * permMatrix n d)
      (borelMatrix_map_borelPointOfMatrix K b (upperBorelDet hb) hb.1)
  have hd : IsUnit (b * (permBlock d : Mat A)).det :=
    isUnit_of_mul_isUnit_left (by rwa [← Matrix.det_mul])
  apply congrArg (FlagScheme.ofRingFlag K)
  exact (matrixFlag_congr' hFrame (hg' := hd)).trans
    (matrixFlag_mul_of_upper (b * permBlock d) c hd hH (upperBorelDet hc) hc.1).symm

private theorem reversal_mul_cancel (w : Equiv.Perm (Fin n)) : Rev * (Rev * w) = w := by
  rw [← mul_assoc, show Rev * Rev = 1 from Equiv.ext fun i => Fin.rev_rev i, one_mul]

private theorem ringPair_relative_upperOrbits (u v w : Equiv.Perm (Fin n))
    (T : Mat K) (hT : IsUnit T) (F G b : Mat A)
    (hF : InRichardson (Rev * u) (Rev * w) F) (hG : InUpperOrbit (Rev * v) G)
    (hb : InUpperBorel b) (hEq : T.map (algebraMap K A) * G = F * b) (i : Fin 3) :
    InUpperOrbit (pairSchubertIndices u v w i)
      (((normalizedReferenceMatrices T i)⁻¹).map (algebraMap K A) * F) := by
  fin_cases i
  · change InUpperOrbit (Rev * u) (((1 : Mat K)⁻¹).map (algebraMap K A) * F)
    rw [inv_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    exact hF.1
  · change InUpperOrbit (Rev * v) ((T⁻¹).map (algebraMap K A) * F)
    have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
    obtain ⟨c, hc, _, hbc⟩ := hb.exists_inv
    have hF' : F = (T.map (algebraMap K A) * G) * c := by
      rw [hEq, Matrix.mul_assoc, hbc, Matrix.mul_one]
    have hRel : (T⁻¹).map (algebraMap K A) * F = G * c := by
      rw [hF', Matrix.mul_assoc (T.map (algebraMap K A)) G c, ← Matrix.mul_assoc,
        ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hd, Matrix.map_one _ (map_zero _) (map_one _),
            Matrix.one_mul]
    exact hRel.symm ▸ ringUpperOrbit_mul_right hG hc
  · change InUpperOrbit w (((permBlock Rev : Mat K)⁻¹).map (algebraMap K A) * F)
    have hi : (permBlock Rev : Mat K)⁻¹ = permBlock Rev :=
      Matrix.inv_eq_right_inv permBlock_rev_mul_self
    rw [hi, permBlock_map_hom]
    have h := inUpperOrbit_rev_mul hF.2
    rwa [reversal_mul_cancel] at h

/-- The first flag of a Richardson pair over any coefficient algebra lifts to the
scheme-theoretic normalized pair intersection. -/
theorem ringPairFlag_factors (u v w : Equiv.Perm (Fin n)) (T : Mat K) (hT : IsUnit T)
    (F G b : Mat A) (hFd : IsUnit F.det)
    (hF : InRichardson (Rev * u) (Rev * w) F) (hG : InUpperOrbit (Rev * v) G)
    (hb : InUpperBorel b) (hEq : T.map (algebraMap K A) * G = F * b) :
    let I := richardsonPairIdeal u v w T hT
    ∃ p : Spec (.of A) ⟶ I.subscheme,
        p ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag F hFd) := by
  let I := richardsonPairIdeal u v w T hT
  let f := FlagScheme.ofRingFlag K (matrixFlag F hFd)
  have hI : I.subschemeι.ker ≤ f.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    change (⨆ i : Fin 3, (schubertVariety K n (pairSchubertIndices u v w i)).comap
      (flagMatrixTranslation (normalizedReferenceMatrices T i)⁻¹
        (Matrix.isUnit_nonsing_inv_det _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (normalizedReferenceMatrices_isUnit T hT i))))) ≤ f.ker
    apply iSup_le
    intro i
    let d := pairSchubertIndices u v w i
    let J := schubertVariety K n d
    let U := normalizedReferenceMatrices T i
    let hU := (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i)
    let g := flagMatrixTranslation U⁻¹ (Matrix.isUnit_nonsing_inv_det _ hU)
    change J.comap g ≤ f.ker
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp]
    have hDet : IsUnit (((U⁻¹).map (algebraMap K A)) * F).det := by
      rw [Matrix.det_mul]
      exact (isUnit_det_map (algebraMap K A) (Matrix.isUnit_nonsing_inv_det _ hU)).mul hFd
    obtain ⟨p, hp⟩ := upperOrbit_ringFlag_factors (K := K) d _ hDet
      (ringPair_relative_upperOrbits u v w T hT F G b hF hG hb hEq i)
    have hfg : f ≫ g = FlagScheme.ofRingFlag K (matrixFlag _ hDet) :=
      flagMatrixTranslation_point U⁻¹ _ F hFd
    rw [hfg, ← hp, ← Scheme.IdealSheafData.ker_subschemeι J]
    exact p.le_ker_comp J.subschemeι
  exact ⟨IsClosedImmersion.lift I.subschemeι f hI, IsClosedImmersion.lift_fac _ _ _⟩


end

end Counting.Incidence
