module

public import SchubertCounting.Paper.CountingGenericCountScheme
public import SchubertCounting.Paper.CountingGenericCountOrbits
public import SchubertCounting.Paper.CountingPerturbConjRich
public import SchubertCounting.SchubertIntersections.CellNormalForm

/-! # Flags of the normalized pair locus -/

@[expose] public section

namespace Counting

open FlagVarieties SchubertIntersections Matrix
open scoped Matrix

variable {n : ℕ} {K : Type} [Field K]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "P" => (permBlock Fin.revPerm : Mat K)

/-- Upper Borel matrices over any field have invertible determinant. -/
theorem upperBorel_det_isUnit {B : Mat K} (hB : InUpperBorel B) : IsUnit B.det := by
  rw [Matrix.det_of_isUpperTriangular (show B.IsUpperTriangular from hB.1)]
  exact IsUnit.prod_univ_iff.mpr hB.2

private theorem upperBorel_of_triangular_det {B : Mat K} (hB : B.IsUpperTriangular)
    (hd : IsUnit B.det) : InUpperBorel B := by
  refine ⟨hB, fun i => isUnit_iff_ne_zero.mpr ?_⟩
  have hprod := hd.ne_zero
  rw [Matrix.det_of_isUpperTriangular hB, Finset.prod_ne_zero_iff] at hprod
  exact hprod i (Finset.mem_univ i)

/-- Two invertible matrices defining the same flag differ by an upper triangular factor on the
right. -/
theorem upper_change_of_same_matrixFlag {A B : Mat K} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (e : matrixFlag A hA = matrixFlag B hB) : ∃ C, InUpperBorel C ∧ B = A * C := by
  let C := A⁻¹ * B
  have hc : IsUnit C.det := by
    change IsUnit (A⁻¹ * B).det
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hA).mul hB
  refine ⟨C, upperBorel_of_triangular_det ((matrixFlag_eq_iff A B hA hB).mp e) hc, ?_⟩
  exact (Matrix.mul_nonsing_inv_cancel_left A B hA).symm

/-- Upper orbit frames are precisely normalized cell frames up to a right
upper Borel factor. -/
private theorem upperOrbit_cellMatrix (w : Equiv.Perm (Fin n)) (M : Mat K) (hM : IsUnit M.det) :
    InUpperOrbit w M ↔ ∃ x B, InUpperBorel B ∧ M = cellMatrix w x * B := by
  constructor
  · rintro ⟨b, c, hb, hc, rfl⟩
    have hbp : IsUnit (b * (permBlock w : Mat K)).det :=
      isUnit_of_mul_isUnit_left (by rwa [← Matrix.det_mul])
    have hC : matrixFlag (b * (permBlock w : Mat K) * c) hM =
        matrixFlag (b * (permBlock w : Mat K)) hbp :=
      matrixFlag_mul_of_upper _ _ _ _ (upperBorel_det_isUnit hc) hc.1
    obtain ⟨x, hx, -⟩ := exists_cellFlag_eq_matrixFlag_upper_perm w
      (b := b) hb.1 (upperBorel_det_isUnit hb) (hgb := hbp)
    obtain ⟨B, hB, he⟩ :=
        upper_change_of_same_matrixFlag (cellMatrix_isUnit_det w x) hM (hx.trans hC.symm)
    exact ⟨x, B, hB, he⟩
  · rintro ⟨x, b, hb, rfl⟩
    have hB : InUpperBorel (cellUpper w x) :=
      ⟨cellUpper_isUpperTriangular w x, fun i => by rw [cellUpper_diag]; exact isUnit_one⟩
    exact ⟨cellUpper w x, b, hB, hb, by rw [cellMatrix_eq_upper_perm]; rfl⟩

/-- A translated affine cell is the upper orbit condition in the inverse
reference frame. -/
theorem translatedSchubertCell_iff_upperOrbit (G H : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (w : Equiv.Perm (Fin n)) :
    InTranslatedSchubertCell G H hG hH w ↔ InUpperOrbit w (G⁻¹ * H) := by
  have hr : IsUnit (G⁻¹ * H).det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hG).mul hH
  rw [upperOrbit_cellMatrix w (G⁻¹ * H) hr]
  constructor
  · rintro ⟨x, hx⟩
    have hxdet : IsUnit (G * cellMatrix w x).det := by
      rw [Matrix.det_mul]
      exact hG.mul (cellMatrix_isUnit_det w x)
    obtain ⟨C, hC, he⟩ := upper_change_of_same_matrixFlag hxdet hH hx.symm
    refine ⟨x, C, hC, ?_⟩
    rw [he, Matrix.mul_assoc G, Matrix.nonsing_inv_mul_cancel_left G _ hG]
  · rintro ⟨x, B, hB, he⟩
    have hh : H = (G * cellMatrix w x) * B := by
      rw [Matrix.mul_assoc, ← he, Matrix.mul_nonsing_inv_cancel_left G _ hG]
    have hdet : IsUnit ((G * cellMatrix w x) * B).det := hh ▸ hH
    have hflag : matrixFlag H hH = matrixFlag ((G * cellMatrix w x) * B) hdet :=
        matrixFlag_congr' hh
    exact ⟨x, hflag.trans (matrixFlag_mul_of_upper _ _ _ _ (upperBorel_det_isUnit hB) hB.1)⟩

private theorem reverse_perm_mul_cancel (w : Equiv.Perm (Fin n)) :
    Fin.revPerm * (Fin.revPerm * w) = w := by
  rw [← mul_assoc, show (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 from
    Equiv.ext fun i => Fin.rev_rev i, one_mul]

private theorem inverse_reverse_frame : P⁻¹ = P := by
  have hP : P * P = 1 := permBlock_rev_mul_self
  exact Matrix.inv_eq_right_inv hP

private theorem lowerOrbit_mul_left {T H : Mat K} {w : Equiv.Perm (Fin n)}
    (hT : IsLowerTri T) (hd : ∀ i, T i i ≠ 0) (h : InLowerOrbit w H) :
    InLowerOrbit w (T * H) := by
  obtain ⟨X, b, hX, hb, rfl⟩ := h
  simp only [← Matrix.mul_assoc]
  exact inLowerOrbit_of_lower (lower_mul hT hX.1)
    (fun i => by rw [lower_mul_diag hT hX.1, hX.2 i, mul_one]; exact hd i) w hb

private theorem upperOrbit_mul_right {M b : Mat K} {w : Equiv.Perm (Fin n)}
    (h : InUpperOrbit w M) (hb : InUpperBorel b) : InUpperOrbit w (M * b) := by
  obtain ⟨c, d, hc, hd, rfl⟩ := h
  exact ⟨c, d * b, hc, hd.mul hb, Matrix.mul_assoc _ _ _⟩

/-- A balanced normalized intersection flag gives the pair with
second flag obtained by applying the inverse lower target. -/
theorem isPairSolution_of_normalized_cells (u v w : Equiv.Perm (Fin n)) (T H : Mat K)
    (hT : IsUnit T) (hLower : IsLowerTri T) (hn : ∀ i, T i i ≠ 0) (hH : IsUnit H.det)
    (hCells : ∀ i, InTranslatedSchubertCell (normalizedReferenceMatrices T i) H
      ((Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i)) hH
      (pairSchubertIndices u v w i)) :
    IsPairSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T H (T⁻¹ * H) := by
  have hOrbit (i : Fin 3) := (translatedSchubertCell_iff_upperOrbit _ _ _ _ _).mp (hCells i)
  have h₁ := hOrbit 0
  change InUpperOrbit (Fin.revPerm * u) ((1 : Mat K)⁻¹ * H) at h₁
  rw [inv_one, Matrix.one_mul] at h₁
  have h₂ : InUpperOrbit (Fin.revPerm * v) (T⁻¹ * H) := hOrbit 1
  have h₃ := hOrbit 2
  change InUpperOrbit w (P⁻¹ * H) at h₃
  rw [inverse_reverse_frame] at h₃
  have hOpp := inLowerOrbit_rev_mul h₃
  rw [← Matrix.mul_assoc, permBlock_rev_mul_self, Matrix.one_mul] at hOpp
  obtain ⟨Ti, hi, hndiag, -, hTi⟩ := exists_lower_inv_of_diag hLower hn
  have hInv : T⁻¹ = Ti := Matrix.inv_eq_right_inv hTi
  refine ⟨⟨h₁, hOpp⟩, ⟨h₂, ?_⟩, 1, inUpperBorel_one, ?_⟩
  · rw [hInv]
    exact lowerOrbit_mul_left hi hndiag hOpp
  · rw [hInv, ← Matrix.mul_assoc, hTi, Matrix.one_mul, Matrix.mul_one]

/-- A Richardson pair yields all three normalized Schubert cell conditions on
its first flag. -/
theorem normalized_cells_of_isPairSolution (u v w : Equiv.Perm (Fin n)) (T H G : Mat K)
    (hT : IsUnit T) (hH : IsUnit H.det)
    (hPair : IsPairSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T H G) :
    ∀ i, InTranslatedSchubertCell (normalizedReferenceMatrices T i) H
      ((Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i)) hH
      (pairSchubertIndices u v w i) := by
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  obtain ⟨h₁, h₂, b, hb, he⟩ := hPair
  intro i
  apply (translatedSchubertCell_iff_upperOrbit _ _ _ _ _).mpr
  fin_cases i
  · change InUpperOrbit (Fin.revPerm * u) ((1 : Mat K)⁻¹ * H)
    rw [inv_one, Matrix.one_mul]
    exact h₁.1
  · change InUpperOrbit (Fin.revPerm * v) (T⁻¹ * H)
    rw [he, Matrix.mul_assoc T, Matrix.nonsing_inv_mul_cancel_left T _ hd]
    exact upperOrbit_mul_right h₂.1 hb
  · change InUpperOrbit w (P⁻¹ * H)
    rw [inverse_reverse_frame]
    have h := inUpperOrbit_rev_mul h₁.2
    rwa [reverse_perm_mul_cancel] at h

end Counting

