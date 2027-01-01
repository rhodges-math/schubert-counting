module

public import SchubertCounting.Paper.CountingDeodharRichardsonFrames
public import SchubertCounting.Paper.CountingDeodharPivotFactor

/-! # Removing an upper Borel factor on the opposite pivot open -/

@[expose] public section

namespace Counting

open FlagVarieties Matrix BruhatIntervals.TypeA
open scoped Matrix

noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A]

local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The lower-unitriangular conventions agree for scalar matrices. -/
theorem IsLowerUni.isLowerUnitriangular {L : Mat A} (hL : IsLowerUni L) :
    IsLowerUnitriangular L :=
  ⟨fun _ _ h => hL.1 _ _ (OrderDual.toDual_lt_toDual.mp h), hL.2⟩

/-- The two forms of lower unitriangularity agree. -/
theorem isLowerUni_of_isLowerUnitriangular {L : Mat A} (hL : IsLowerUnitriangular L) :
    IsLowerUni L :=
  ⟨fun _ _ h => hL.1 (OrderDual.toDual_lt_toDual.mpr h), hL.2⟩

/-- `P_z L` is invertible for a lower unitriangular `L`. -/
theorem pivotLeft_det_isUnit (z : Equiv.Perm (Fin n)) {L : Mat A} (hL : IsLowerUni L) :
    IsUnit (permBlock z * L).det :=
  isUnit_det_perm_mul z hL.isLowerUnitriangular

/-- `L P_z` is invertible for a lower unitriangular `L`. -/
theorem pivotRight_det_isUnit (z : Equiv.Perm (Fin n)) {L : Mat A} (hL : IsLowerUni L) :
    IsUnit (L * permBlock z).det := by
  have h := pivotLeft_det_isUnit z hL
  rwa [Matrix.det_mul, mul_comm, ← Matrix.det_mul] at h

/-- The normalizations needed to remove the upper Borel factor from a pivot
frame while preserving its ordinary Schubert cell. -/
structure RichardsonPivotSlice (a z : Equiv.Perm (Fin n)) (H : Mat A) (hH : IsUnit H.det) where
  /-- The lower unipotent pivot matrix of the frame. -/
  pivot : Mat A
  pivot_lower : IsLowerUni pivot
  /-- The upper Borel factor removed from the frame. -/
  upper : Mat A
  upper_borel : InUpperBorel upper
  /-- The lower unipotent matrix of the opposite pivot frame. -/
  opposite : Mat A
  opposite_lower : IsLowerUni opposite
  frame_eq : permBlock z * pivot = upper * opposite * permBlock z
  original_flag : matrixFlag (permBlock z * pivot) (pivotLeft_det_isUnit z pivot_lower) =
      matrixFlag H hH
  /-- The Richardson cell coordinates of the normalized frame. -/
  point : {q : RichardsonCellIndex a z → A // (richardsonCellRelative a z q).IsUpperTriangular}
  slice_flag : matrixFlag (richardsonCellFirst a z point.val)
      (richardsonCellFirst_det_isUnit a z point.val) =
    matrixFlag (opposite * permBlock z) (pivotRight_det_isUnit z opposite_lower)

/-- A frame in the ordinary affine cell and the opposite pivot big cell
admits the upper Borel correction to the Richardson stratum. -/
theorem nonempty_richardsonPivotSlice (a z : Equiv.Perm (Fin n)) (H : Mat A) (hH : IsUnit H.det)
    (hUpper : InUpperOrbit a H) (hz : InBigCell z (matrixFlag H hH)) :
    Nonempty (RichardsonPivotSlice a z H hH) := by
  obtain ⟨L, hL, hMatrix⟩ := bigCellMatrix_eq_perm_mul hz
  have hL' : IsLowerUni L := isLowerUni_of_isLowerUnitriangular hL
  have hPivot : matrixFlag (permBlock z * L) (pivotLeft_det_isUnit z hL') = matrixFlag H hH :=
    (matrixFlag_congr' hMatrix.symm).trans (matrixFlag_bigCellMatrix hz)
  obtain ⟨b, X, hb, hX, hFac⟩ := pivotFrame_upper_mul_lower z L hL'
  obtain ⟨c, hc, hHc⟩ := upperBorel_change_of_matrixFlag_eq _ hH hPivot
  obtain ⟨b', hb', hbb', -⟩ := hb.exists_inv
  obtain ⟨c', hc', -, hcc'⟩ := hc.exists_inv
  have hMove : b' * H * c' = X * permBlock z := by
    rw [hHc, hFac]
    calc
      b' * (b * X * permBlock z * c) * c' =
        (b' * b) * (X * permBlock z) * (c * c') := by simp only [Matrix.mul_assoc]
      _ = X * permBlock z := by rw [hbb', hcc', Matrix.one_mul, Matrix.mul_one]
  have hUpper' : InUpperOrbit a (X * permBlock z) := by
    rw [← hMove]
    obtain ⟨b₁, b₂, hb₁, hb₂, hEq⟩ := hUpper
    exact ⟨b' * b₁, b₂ * c', hb'.mul hb₁, hb₂.mul hc', by rw [hEq]; simp only [Matrix.mul_assoc]⟩
  have hLower : InLowerOrbit z (X * permBlock z) :=
    ⟨X, 1, hX, inUpperBorel_one, (Matrix.mul_one _).symm⟩
  obtain ⟨q, hq, hFlag⟩ :=
    exists_richardsonCellPoint_of_frame a z _ (pivotRight_det_isUnit z hX) ⟨hUpper', hLower⟩
  exact ⟨⟨L, hL', b, hb, X, hX, hFac, hPivot, ⟨q, hq⟩, hFlag⟩⟩

end

end Counting
