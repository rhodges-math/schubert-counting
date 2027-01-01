module

public import SchubertCounting.Paper.CountingDeodharPivotSlice
public import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange

/-! # The pivot correction fixes points already in the opposite cell -/

@[expose] public section

namespace Counting

open Matrix FlagVarieties FlagVarieties.Foundations.QuotientCharts SchubertIntersections
open scoped Matrix

noncomputable section

universe u

variable {n : ℕ} {A B : Type u} [CommRing A] [CommRing B]

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))

private theorem isLowerUni_map_ringHom (f : A →+* B) {L : Mat A} (hL : IsLowerUni L) :
    IsLowerUni (L.map f) :=
  ⟨fun i j h => by rw [Matrix.map_apply, hL.1 i j h, map_zero],
    fun i => by rw [Matrix.map_apply, hL.2 i, map_one]⟩

/-- Ring homomorphisms carry equality of matrix flags to equality of the
flags of the mapped frames. -/
theorem matrixFlag_eq_map_ringHom (f : A →+* B) {F G : Mat A}
    (hF : IsUnit F.det) (hG : IsUnit G.det) (h : matrixFlag F hF = matrixFlag G hG) :
    matrixFlag (F.map f) (isUnit_det_map f hF) = matrixFlag (G.map f) (isUnit_det_map f hG) := by
  let : Algebra A B := f.toAlgebra
  exact (matrixFlag_map F hF (isUnit_det_map f hF)).symm.trans <|
    (congrArg (coordinateRingFlagBaseChange (B := B)) h).trans
      (matrixFlag_map G hG (isUnit_det_map f hG))

private theorem upper_mul_lower_eq_of_isLowerUni {b X Y : Mat B}
    (hb : InUpperBorel b) (hX : IsLowerUni X) (hY : IsLowerUni Y) (he : b * X = Y) : X = Y := by
  obtain ⟨X', hX', _, hXX'⟩ := hX.exists_lowerUni_inv
  have hB : b = Y * X' := by rw [← he, Matrix.mul_assoc, hXX', Matrix.mul_one]
  have hbLower : IsLowerUni b := hB.symm ▸ hY.mul hX'
  have hbOne : b = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hbLower.1 i j hij, Matrix.one_apply_ne hij.ne]
    · rw [hbLower.2 i, Matrix.one_apply_eq]
    · rw [hb.1 i j hij, Matrix.one_apply_ne hij.ne']
  rwa [hbOne, Matrix.one_mul] at he

private theorem exists_oppositeLower_frame (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → B) :
    ∃ L : Mat B, IsLowerUni L ∧ richardsonCellSecond a z q = L * permBlock z := by
  let U := cellUpper (Rev * z) (q ∘ Sum.inr)
  let P : Mat B := permBlock Rev
  refine ⟨P * U * P, ⟨fun i j hij => ?_, fun i => ?_⟩, ?_⟩
  · have hEntry := permBlock_mul_mul_permBlock_apply Rev Rev U i j
    rw [Fin.revPerm_symm] at hEntry
    exact hEntry.trans (cellUpper_isUpperTriangular (Rev * z) _ (Fin.rev_lt_rev.mpr hij))
  · have hEntry := permBlock_mul_mul_permBlock_apply Rev Rev U i i
    rw [Fin.revPerm_symm] at hEntry
    exact hEntry.trans (cellUpper_diag (Rev * z) _ (Rev i))
  · rw [richardsonCellSecond, cellMatrix_eq_upper_perm, Matrix.mul_assoc, Matrix.mul_assoc,
      permBlock_mul]
    rfl

/-- If a normalized input frame becomes a Richardson flag after base change,
the first flag of the pivot slice point specializes to that same flag. -/
theorem richardsonPivotSlice_fixed (f : A →+* B) (a z : Equiv.Perm (Fin n)) (H : Mat A)
    (hH : IsUnit H.det) (s : RichardsonPivotSlice a z H hH)
    (q : RichardsonCellIndex a z → B) (hq : (richardsonCellRelative a z q).IsUpperTriangular)
    (hFlag : matrixFlag (H.map f) (isUnit_det_map f hH) =
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q)) :
    matrixFlag (richardsonCellFirst a z (f ∘ s.point.val))
        (richardsonCellFirst_det_isUnit a z (f ∘ s.point.val)) =
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) := by
  let L := s.pivot.map f
  let b := s.upper.map f
  let X := s.opposite.map f
  have hL : IsLowerUni L := isLowerUni_map_ringHom f s.pivot_lower
  have hX : IsLowerUni X := isLowerUni_map_ringHom f s.opposite_lower
  have hb : InUpperBorel b := inUpperBorel_map_hom f s.upper_borel
  have hFlagL : matrixFlag (permBlock z * L) (pivotLeft_det_isUnit z hL) =
      matrixFlag (H.map f) (isUnit_det_map f hH) := by
    have h := matrixFlag_eq_map_ringHom f _ hH s.original_flag
    have hMap : (permBlock z * s.pivot).map f = permBlock z * L := by
      rw [Matrix.map_mul, permBlock_map_hom]
    exact (matrixFlag_congr' hMap.symm).trans h
  obtain ⟨Y, hY, hFrameY⟩ := exists_oppositeLower_frame a z q
  have hRel := (richardsonCellRelative_iff_flags a z q).mp hq
  have hMul : (permBlock z * L) = b * X * permBlock z := by
    have h := congrArg (fun M : Mat A => M.map f) s.frame_eq
    simpa only [Matrix.map_mul, permBlock_map_hom, L, b, X] using h
  have hL' : L = cellLower (Rev * z) (q ∘ Sum.inr) := by
    apply perm_mul_eq_of_matrixFlag_eq z hL.isLowerUnitriangular
        (cellLower_isLowerUnitriangular _ _)
    exact (hFlagL.trans (hFlag.trans hRel)).trans
      (matrixFlag_congr' (richardsonCellSecond_eq_perm_mul a z q))
  have hSame : (b * X) * permBlock z = Y * permBlock z := by
    rw [← hMul, hL', ← richardsonCellSecond_eq_perm_mul, hFrameY]
  have hP : IsUnit (permBlock z : Mat B) :=
    IsUnit.of_mul_eq_one (permBlock z.symm) (by
      rw [permBlock_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permBlock_one])
  have hXY : X = Y := upper_mul_lower_eq_of_isLowerUni hb hX hY (hP.mul_right_cancel hSame)
  have hSlice : matrixFlag (richardsonCellFirst a z (f ∘ s.point.val))
        (richardsonCellFirst_det_isUnit a z (f ∘ s.point.val)) =
      matrixFlag (X * permBlock z) (pivotRight_det_isUnit z hX) := by
    have h := matrixFlag_eq_map_ringHom f _ _ s.slice_flag
    have hMap : (s.opposite * permBlock z).map f = X * permBlock z := by
      rw [Matrix.map_mul, permBlock_map_hom]
    exact (matrixFlag_congr' (richardsonCellFirst_map f a z s.point.val).symm).trans
      (h.trans (matrixFlag_congr' hMap))
  have hXYFlag : matrixFlag (X * permBlock z) (pivotRight_det_isUnit z hX) =
      matrixFlag (Y * permBlock z) (pivotRight_det_isUnit z hY) :=
    matrixFlag_congr' (congrArg (fun M : Mat B => M * permBlock z) hXY)
  have hYFlag : matrixFlag (Y * permBlock z) (pivotRight_det_isUnit z hY) =
      matrixFlag (richardsonCellSecond a z q) (richardsonCellSecond_det_isUnit a z q) :=
    matrixFlag_congr' hFrameY.symm
  exact hSlice.trans (hXYFlag.trans (hYFlag.trans hRel.symm))

end

end Counting
