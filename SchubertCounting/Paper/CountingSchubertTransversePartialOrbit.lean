module

public import SchubertCounting.Paper.CountingSchubertTransversePartialClosure
public import SchubertCounting.Paper.CountingSchubertTransversePartialImageChart
public import SchubertCounting.FlagVarieties.Charts.Cover

/-! # Affine cell maps and translated partial Schubert scheme images -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations FlagVarieties.Foundations.QuotientCharts SchubertIntersections
universe u
variable {K : Type u} [Field K] {n s : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)

private theorem flag_bigCell_hom_ext {Y : Scheme.{u}} (f g : FlagScheme K n ⟶ Y)
    (h : ∀ v, bigCellChart K v ≫ f = bigCellChart K v ≫ g) : f = g := by
  have hc : TopologicalSpace.IsOpenCover (bigCell (n := n) K) := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (exists_mem_bigCell K x)
  let U := (FlagScheme K n).openCoverOfIsOpenCover _ hc
  apply U.hom_ext
  intro v
  let i : (bigCell K v).toScheme ⟶ FlagScheme K n := (bigCell K v).ι
  let j := bigCellChart K v
  have hr : Set.range i = Set.range j := (Scheme.Opens.range_ι _).trans rfl
  let e := IsOpenImmersion.isoOfRangeEq i j hr
  change i ≫ f = i ≫ g
  rw [← show e.hom ≫ j = i from IsOpenImmersion.isoOfRangeEq_hom_fac i j hr]
  simp only [Category.assoc]
  exact congrArg (fun k => e.hom ≫ k) (h v)

/-- Left multiplication by an invertible matrix and its inverse are mutually
inverse translations of the full flag scheme. -/
theorem flagMatrixTranslation_comp_inverse (G : Mat K) (hG : IsUnit G.det) :
    flagMatrixTranslation G hG ≫ flagMatrixTranslation G⁻¹ (Matrix.isUnit_nonsing_inv_det G hG) =
      𝟙 (FlagScheme K n) := by
  apply flag_bigCell_hom_ext
  intro v
  let hF := inBigCell_bigCellUniversalFlag K v
  let M := bigCellMatrix hF
  let hM := isUnit_det_bigCellMatrix hF
  have e : bigCellChart K v = FlagScheme.ofRingFlag K (matrixFlag M hM) := by
    rw [bigCellChart_eq_ofRingFlag, matrixFlag_bigCellMatrix hF]
  rw [e]
  change FlagScheme.ofRingFlag K (matrixFlag M hM) ≫ flagMatrixTranslation G hG ≫
      flagMatrixTranslation G⁻¹ (Matrix.isUnit_nonsing_inv_det G hG) =
    FlagScheme.ofRingFlag K (matrixFlag M hM) ≫ 𝟙 _
  rw [← Category.assoc, flagMatrixTranslation_point, flagMatrixTranslation_point, Category.comp_id]
  apply congrArg (FlagScheme.ofRingFlag K)
  apply matrixFlag_congr'
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hG, Matrix.map_one,
    Matrix.one_mul] <;> simp only [map_zero, map_one]

/-- The other inverse law for left translations. -/
theorem flagMatrixTranslation_inverse_comp (G : Mat K) (hG : IsUnit G.det) :
    flagMatrixTranslation G⁻¹ (Matrix.isUnit_nonsing_inv_det G hG) ≫ flagMatrixTranslation G hG =
      𝟙 (FlagScheme K n) := by
  apply flag_bigCell_hom_ext
  intro v
  let hF := inBigCell_bigCellUniversalFlag K v
  let M := bigCellMatrix hF
  let hM := isUnit_det_bigCellMatrix hF
  have e : bigCellChart K v = FlagScheme.ofRingFlag K (matrixFlag M hM) := by
    rw [bigCellChart_eq_ofRingFlag, matrixFlag_bigCellMatrix hF]
  rw [e]
  change FlagScheme.ofRingFlag K (matrixFlag M hM) ≫
      flagMatrixTranslation G⁻¹ (Matrix.isUnit_nonsing_inv_det G hG) ≫ flagMatrixTranslation G hG =
    FlagScheme.ofRingFlag K (matrixFlag M hM) ≫ 𝟙 _
  rw [← Category.assoc, flagMatrixTranslation_point, flagMatrixTranslation_point, Category.comp_id]
  apply congrArg (FlagScheme.ofRingFlag K)
  apply matrixFlag_congr'
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hG, Matrix.map_one,
    Matrix.one_mul] <;> simp only [map_zero, map_one]

private theorem idealSheaf_map_of_inverse {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 _) (h' : g ≫ f = 𝟙 _) :
    I.map f = I.comap g := by
  apply le_antisymm
  · have hle := Scheme.IdealSheafData.comap_map_le I f
    have e : ((I.map f).comap f).comap g ≤ I.comap g := Scheme.IdealSheafData.comap_mono g hle
    rwa [← Scheme.IdealSheafData.comap_comp, h', Scheme.IdealSheafData.comap_id] at e
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, h,
      Scheme.IdealSheafData.comap_id]

/-- The inversion-coordinate affine cell, mapped to the complete flag scheme. -/
noncomputable def affineSchubertCellMap (w : Equiv.Perm (Fin n)) :
    Spec (.of (MvPolynomial (CellIndex w) K)) ⟶ FlagScheme K n :=
  FlagScheme.ofRingFlag K (cellFlag w MvPolynomial.X)

/-- Evaluation of the affine Schubert cell map over an arbitrary coefficient algebra. -/
theorem affineSchubertCellMap_point {A : Type u} [CommRing A] [Algebra K A] (w : Equiv.Perm (Fin n))
    (x : CellIndex w → A) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      affineSchubertCellMap (K := K) w = FlagScheme.ofRingFlag K (cellFlag w x) := by
  let P := MvPolynomial (CellIndex w) K
  let e : P →ₐ[K] A := MvPolynomial.aeval x
  let _ : Algebra P A := e.toRingHom.toAlgebra
  let _ : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  have hm : (cellMatrix w MvPolynomial.X : Mat P).map (algebraMap P A) = cellMatrix w x := by
    rw [map_cellMatrix]
    congr 1
    ext i
    exact MvPolynomial.aeval_X x i
  change Spec.map (CommRingCat.ofHom (algebraMap P A)) ≫ FlagScheme.ofRingFlag K (cellFlag w _) = _
  rw [FlagScheme.ofRingFlag_baseChange]
  apply congrArg (FlagScheme.ofRingFlag K)
  change coordinateRingFlagBaseChange (B := A) (matrixFlag (cellMatrix w MvPolynomial.X)
    (cellMatrix_isUnit_det w _)) = matrixFlag (cellMatrix w x) (cellMatrix_isUnit_det w x)
  exact (matrixFlag_map _ _ (isUnit_det_map (algebraMap P A) (cellMatrix_isUnit_det w _))).trans
    (matrixFlag_congr' hm)

/-- The orbit map and the normalized affine cell map have the same scheme
image since each factors through the other over its affine source. -/
theorem affineSchubertCellMap_ker (w : Equiv.Perm (Fin n)) :
    (affineSchubertCellMap (K := K) w).ker = schubertVariety K n w := by
  let B := BorelCoord K n
  let b := borelMatrix K n
  let f := schubertOrbitMap K n w
  let c := affineSchubertCellMap (K := K) w
  have hb : b.IsUpperTriangular := borelMatrix_blockTriangular K n
  have hbd : IsUnit b.det := isUnit_det_borelMatrix K n
  have hd : IsUnit (b * (w.symm.toPEquiv.toMatrix : Mat B)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_iff_isUnit_det _).mpr hbd |>.mul
      (IsUnit.of_mul_eq_one (permBlock w.symm) (by
        change (permBlock w * permBlock w.symm : Mat B) = 1
        rw [permBlock_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permBlock_one])))
  obtain ⟨x, hx, -⟩ := exists_cellFlag_eq_matrixFlag_upper_perm w hb hbd (hgb := hd)
  have hf : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫ c = f := by
    have hpoint := schubertOrbitMap_point (R := K) (n := n) w (AlgHom.id K B)
    have hmat : b.map (AlgHom.id K B) * permMatrix n w =
        b * (w.symm.toPEquiv.toMatrix : Mat B) := by
      rw [AlgHom.coe_id, Matrix.map_id]
      rfl
    change Spec.map (𝟙 (CommRingCat.of B)) ≫ f = _ at hpoint
    rw [Spec.map_id, Category.id_comp] at hpoint
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      affineSchubertCellMap (K := K) w = f
    rw [affineSchubertCellMap_point, hx, hpoint]
    exact congrArg (FlagScheme.ofRingFlag K) (matrixFlag_congr' hmat.symm)
  let x₀ : CellIndex w → MvPolynomial (CellIndex w) K := MvPolynomial.X
  obtain ⟨b', hb'd, hb', hgb', hxb'⟩ := cellFlag_eq_upper_perm w x₀
  let k := borelPointOfMatrix K b' hb'd hb'
  have hc : Spec.map (CommRingCat.ofHom k.toRingHom) ≫ f = c := by
    rw [schubertOrbitMap_point]
    have hm : (borelMatrix K n).map k * permMatrix n w =
        b' * (w.symm.toPEquiv.toMatrix : Mat (MvPolynomial (CellIndex w) K)) := by
      rw [borelMatrix_map_borelPointOfMatrix]
      rfl
    exact congrArg (FlagScheme.ofRingFlag K) ((matrixFlag_congr' hm).trans hxb'.symm)
  change c.ker = f.ker
  exact le_antisymm (hf ▸ Scheme.Hom.le_ker_comp _ _) (hc ▸ Scheme.Hom.le_ker_comp _ _)

/-- The translated affine cell map with the specified quotient steps retained. -/
noncomputable def translatedPartialCellMap (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) :
    Spec (.of (MvPolynomial (CellIndex w) K)) ⟶ partialFlagScheme K d :=
  affineSchubertCellMap w ≫ flagMatrixTranslation G hG ≫ completeToPartialFlag K d

/-- Its scheme image is the translated partial Schubert closure. -/
theorem translatedPartialCellMap_ker (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) :
    (translatedPartialCellMap d G hG w).ker = translatedPartialSchubertClosureIdeal d G hG w := by
  have he := idealSheaf_map_of_inverse (schubertVariety K n w)
    (flagMatrixTranslation G hG) (flagMatrixTranslation G⁻¹ (Matrix.isUnit_nonsing_inv_det G hG))
    (flagMatrixTranslation_comp_inverse G hG) (flagMatrixTranslation_inverse_comp G hG)
  rw [translatedPartialCellMap, ← Category.assoc, Scheme.Hom.ker_comp, Scheme.Hom.ker_comp,
    affineSchubertCellMap_ker, he]
  rfl

end Counting
