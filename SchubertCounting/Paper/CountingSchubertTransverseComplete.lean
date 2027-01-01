module

public import SchubertCounting.Paper.CountingSchubertTransverseClosure
public import SchubertCounting.Paper.CountingSchubertTransverseCellTangent

/-! # Transversality of complete Schubert cells in arbitrary characteristic -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties FlagVarieties.Foundations
open FlagVarieties.Foundations.QuotientCharts Schubert Schubert.Geometry SchubertIntersections
open scoped Matrix

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "unitOfDet" => fun M => Iff.mpr (Matrix.isUnit_iff_isUnit_det M)
local notation "L" => FinPermutation.length (Fin.revPerm : FinPermutation n)

/-- The ground field is an algebra over the dual numbers through the first projection. -/
local instance completeTransverseReductionAlgebra : Algebra D K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom.toAlgebra

/-- Membership of a column flag in a translated affine Schubert cell, expressed
with its unique inversion coordinates. This applies to both fields and dual numbers. -/
def InTranslatedSchubertCell {R : Type u} [CommRing R] (G H : Mat R)
    (hG : IsUnit G.det) (hH : IsUnit H.det) (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ x : CellIndex w → R, matrixFlag H hH = matrixFlag (G * cellMatrix w x)
    (by rw [Matrix.det_mul]; exact hG.mul (cellMatrix_isUnit_det w x))

/-- The common-frame relative-position predicate is membership in the translated
Schubert cell on field-valued points. -/
theorem schubert_relativePosition_iff_cell (G H : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (w : Equiv.Perm (Fin n)) :
    SchubertRelativePosition w (conormalFrameFlag H (unitOfDet _ hH))
      (conormalFrameFlag G (unitOfDet _ hG)) ↔ InTranslatedSchubertCell G H hG hH w := by
  constructor
  · intro hr
    obtain ⟨x, hx⟩ := (schubert_dual_cell_lift_iff G H 0 hG hH w hr).mpr
      (by rw [map_zero]; exact Submodule.zero_mem _)
    let x₀ (i : CellIndex w) := (x i).fst
    refine ⟨x₀, ?_⟩
    let M := dualFrame G 0 * cellMatrix w x
    have hM : IsUnit M.det := by
      change IsUnit (dualFrame G 0 * cellMatrix w x).det
      rw [Matrix.det_mul]
      exact (dualFrame_isUnit_det G 0 hG).mul (cellMatrix_isUnit_det w x)
    have hmap : M.map (algebraMap D K) = G * cellMatrix w x₀ := by
      change (dualFrame G 0 * cellMatrix w x).map (algebraMap D K) = _
      rw [Matrix.map_mul, map_cellMatrix]
      rfl
    have hM' : IsUnit (M.map (algebraMap D K)).det :=
      isUnit_det_map (algebraMap D K) hM
    have h := congrArg (coordinateRingFlagBaseChange (B := K)) hx
    exact (dual_frame_flag_specialize H (0 * H) hH).symm.trans
      (h.trans ((matrixFlag_map M hM hM').trans (matrixFlag_congr' hmap)))
  · rintro ⟨x, hx⟩
    let U := cellUpper w x
    have hdU : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (cellUpper_isUpperTriangular w x)]
      exact Finset.prod_eq_one fun i _ => cellUpper_diag w x i
    have hUd : IsUnit U.det := hdU.symm ▸ isUnit_one
    let T := G * U
    have hT : IsUnit T := (unitOfDet _ hG).mul (unitOfDet _ hUd)
    refine ⟨T, hT, ?_, ?_⟩
    · exact congrArg RingFlag.toFieldFlag
        (matrixFlag_mul_of_upper G U hG _ hUd (cellUpper_isUpperTriangular w x))
    · have he : T * permBlock w = G * cellMatrix w x := by
        change G * U * permBlock w = _
        rw [Matrix.mul_assoc, cellMatrix_eq_upper_perm]
        rfl
      exact congrArg RingFlag.toFieldFlag ((matrixFlag_congr' he).trans hx.symm)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Surjectivity of the common normal map is transversality of the cells:
any given ambient tangent vectors can be matched modulo the respective cell tangents. -/
theorem schubert_cells_transverse_of_normal
    (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det) (H : Mat K) (hH : IsUnit H.det)
    (w : ι → Equiv.Perm (Fin n))
    (hmem : ∀ a, InTranslatedSchubertCell (G a) H (hG a) hH (w a))
    (htrans : Function.Surjective (schubertNormalMap (conormalFrameFlag H (unitOfDet _ hH))
      (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (d : ι → Mat K) :
    ∃ A : Mat K, ∀ a,
      InTranslatedSchubertCell (dualFrame (G a) 0) (dualFrame H ((A - d a) * H))
        (dualFrame_isUnit_det _ _ (hG a)) (dualFrame_isUnit_det _ _ hH) (w a) := by
  let F := conormalFrameFlag H (unitOfDet _ hH)
  let E (a : ι) := conormalFrameFlag (G a) (unitOfDet _ (hG a))
  let S (a : ι) := flagStabilizer F ⊔ flagStabilizer (E a)
  obtain ⟨B, hB⟩ := htrans (fun a => (S a).mkQ (Matrix.toLin' (d a)))
  let A := LinearMap.toMatrix' B
  refine ⟨A, fun a => ?_⟩
  have hs : Matrix.toLin' (A - d a) ∈ S a := by
    change Matrix.toLin' (LinearMap.toMatrix' B - d a) ∈ S a
    rw [map_sub, Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
    exact (Submodule.Quotient.eq (S a)).mp (congrFun hB a)
  have hr := (schubert_relativePosition_iff_cell (G a) H (hG a) hH (w a)).mpr (hmem a)
  exact (schubert_dual_cell_lift_iff (G a) H (A - d a) (hG a) hH (w a) hr).mpr hs

variable [IsAlgClosed K]

/-- At expected dimension zero, each rational point of the closure intersection
is a point of the intersection of the prescribed affine cells. -/
theorem translatedSchubert_point_in_cells
    (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det) (w : ι → Equiv.Perm (Fin n))
    (htrans : ∀ F : CompleteFlag K n, Function.Surjective
      (schubertNormalMap F (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (hdim : (∑ a : ι, (L - FinPermutation.length (w a))) = L)
    (p : Spec (.of K) ⟶ (translatedSchubertIdeal G hG w).subscheme)
    (hp : p ≫ (translatedSchubertIdeal G hG w).subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _) :
    ∃ (H : Mat K) (hH : IsUnit H.det),
      p ≫ (translatedSchubertIdeal G hG w).subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) ∧
        ∀ a, InTranslatedSchubertCell (G a) H (hG a) hH (w a) := by
  let I := translatedSchubertIdeal G hG w
  obtain ⟨P, hP⟩ := FlagScheme.exists_eq_ofRingFlag (p ≫ I.subschemeι) (by
    rw [Category.assoc, hp, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])
  obtain ⟨H, hH, eH⟩ := exists_matrixFlag_eq P
  have hF : p ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) :=
    hP.symm.trans (congrArg (FlagScheme.ofRingFlag K) eH.symm)
  refine ⟨H, hH, hF, ?_⟩
  let hGᵢ (a : ι) := Matrix.isUnit_nonsing_inv_det (G a) (hG a)
  let H' (a : ι) := (G a)⁻¹ * H
  have hH' (a : ι) : IsUnit (H' a).det := by
    change IsUnit ((G a)⁻¹ * H).det
    rw [Matrix.det_mul]
    exact (hGᵢ a).mul hH
  have hmem (a : ι) : FlagScheme.ofRingFlag K (matrixFlag (H' a) (hH' a))
      (IsLocalRing.closedPoint K) ∈ (schubertVariety K n (w a)).support := by
    obtain ⟨p', hp'⟩ := translatedSchubert_point_factors G hG w a p
    have hPr : p' ≫ (schubertVariety K n (w a)).subschemeι =
        FlagScheme.ofRingFlag K (matrixFlag (H' a) (hH' a)) := by
      rw [hp', ← Category.assoc, hF]
      exact (flagMatrixTranslation_point (G a)⁻¹ (hGᵢ a) H hH).trans
        (congrArg (FlagScheme.ofRingFlag K) (matrixFlag_congr' (by ext i j; rfl)))
    rw [← hPr]
    change (schubertVariety K n (w a)).subschemeι (p' (IsLocalRing.closedPoint K)) ∈
      ((schubertVariety K n (w a)).support : Set (FlagScheme K n))
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  have hrel := transverse_closures_avoid_boundary G
    (fun a => unitOfDet _ (hG a)) H (unitOfDet _ hH) w hmem (htrans _) hdim
  exact fun a => (schubert_relativePosition_iff_cell (G a) H (hG a) hH (w a)).mp (hrel a)

/-- **Transversality of complete Schubert cells.** On one nonempty principal open of
the reference flag charts, all Schubert cell intersections are transverse. At expected
dimension zero, the closure intersections are finite and reduced and have every point
in the intersection of the open cells. -/
theorem schubert_transversality_complete :
    ∃ q : MvPolynomial (ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n))) K, q ≠ 0 ∧
      ∀ x : ι → CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → K,
        MvPolynomial.aeval (fun a : ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) =>
          x a.1 a.2) q ≠ 0 →
        let G (a : ι) := cellMatrix Fin.revPerm (x a)
        let hG (a : ι) := cellMatrix_isUnit_det Fin.revPerm (x a)
        (∀ (w : ι → Equiv.Perm (Fin n)) (H : Mat K) (hH : IsUnit H.det),
          (∀ a, InTranslatedSchubertCell (G a) H (hG a) hH (w a)) →
          ∀ d : ι → Mat K, ∃ A : Mat K, ∀ a,
            InTranslatedSchubertCell (dualFrame (G a) 0) (dualFrame H ((A - d a) * H))
              (dualFrame_isUnit_det _ _ (hG a)) (dualFrame_isUnit_det _ _ hH) (w a)) ∧
        ∀ w : ι → Equiv.Perm (Fin n), (∑ a : ι, (L - FinPermutation.length (w a))) = L →
          let I := translatedSchubertIdeal G hG w
          IsFinite (I.subschemeι ≫ FlagScheme.toSpec K n) ∧ IsReduced I.subscheme ∧
            ∀ p : Spec (.of K) ⟶ I.subscheme,
              p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _ →
              ∃ (H : Mat K) (hH : IsUnit H.det),
                p ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) ∧
                  ∀ a, InTranslatedSchubertCell (G a) H (hG a) hH (w a) := by
  obtain ⟨q, hq, hopen⟩ := exists_complete_flag_transverse_open (K := K) (n := n) (ι := ι)
  refine ⟨q, hq, fun x hx => ?_⟩
  obtain ⟨hn, hc⟩ := hopen x hx
  refine ⟨fun w H hH hmem d => schubert_cells_transverse_of_normal _ _ H hH w hmem (hn _) d,
    fun w hw => ?_⟩
  exact ⟨(hc w hw).1, (hc w hw).2, translatedSchubert_point_in_cells _ _ w hn hw⟩

end Counting
