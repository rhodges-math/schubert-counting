module

public import SchubertCounting.Paper.CountingLetterRankFullBase
public import SchubertCounting.Paper.CountingLetterRankRationalOrder

/-! # Attaining the determinant order of a Laurent pencil

Only the full reduced pencil is used to choose the substitution. Undoing the
normalization returns the original order multiplied by the tensor size.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

/-- The rational division subring and the ambient last-group series ring give the same
fullness test for a pencil. -/
theorem isUnit_freeExtension_pencil_iff {E ι n : Type*} [DivisionRing E] [Fintype ι]
    [LinearOrder ι] [WellFoundedLT ι] [Fintype n] [DecidableEq n]
    (C : Option ι → Matrix n n E) :
    IsUnit (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter) ↔
      IsUnit (evalDivisionPencil MNSeries.C C magnusLetter) := by
  have he : (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter).map
        (FreeExtension.seriesIncl (ι := ι)) = evalDivisionPencil MNSeries.C C magnusLetter := by
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.map_apply, evalDivisionPencil, map_add, map_sum, map_mul,
      FreeExtension.seriesIncl_coeffIncl, FreeExtension.seriesIncl_letter]
  rw [← he]
  exact (SkewFields.isUnit_map_iff _ _).symm

variable {k : Type} [Field k] [Finite k] {ι n : Type}
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype n] [DecidableEq n] {r : ℕ}

/-- A full Laurent pencil has a constant affine tensor substitution over the ground field
attaining its determinant order times the tensor size. -/
theorem exists_letterTensorLaur_order_eq
    (C : Option ι → Matrix n n (Laur (SkewD k r))) (hC : IsUnit (rationalLetterPencilLaur C)) :
    ∃ (h : ℕ) (X : ι → Matrix (Fin h) (Fin h) k), 0 < h ∧
      detOrder (letterTensorLaur (RingHom.id _) C (fun i => (optLetter X i).map (constD k r))) =
        scaleDetOrder h (detOrder (rationalLetterPencilLaur C)) := by
  classical
  let e := (Fintype.equivFin n).symm
  let B := fun i => (C i).submatrix e e
  have hB : letterPencilLaur B = (letterPencilLaur C).submatrix e e := rfl
  have ho : detOrder (letterPencilLaur B) = detOrder (rationalLetterPencilLaur C) := by
    rw [hB, detOrder_submatrix_equiv, ← rationalLetterPencilLaur_map, detOrder_mapL]
  have hBu : IsUnit (letterPencilLaur B) := by
    rw [hB, ← rationalLetterPencilLaur_map]
    exact isUnit_submatrix (hC.map (mapL FreeExtension.seriesIncl).mapMatrix) e
  obtain ⟨d, hd⟩ := exists_isOrdDet hBu
  obtain ⟨P, Q, hP, hQ, hint, hred⟩ := letterPencilLaur_normalize B hBu
  let R := fun i => redMat (P * B i * Q)
  have hr : IsUnit (evalDivisionPencil FreeExtension.coeffIncl R FreeExtension.letter) :=
    (isUnit_freeExtension_pencil_iff R).mpr hred
  obtain ⟨h, X, hh, -, hx⟩ := exists_letterAffine_family_base
    (fun _ : Unit => Fintype.card n) (fun _ => R) (fun _ => hr)
  let Y := fun i => (optLetter X i).map (constD k r)
  have hD := letterTensorOrder_eq (RingHom.id _) B hd Y
    (fun i p q c => constD_comm (optLetter X i p q) c) hP hQ hint hred (hx ())
  let e' := e.prodCongr (Equiv.refl (Fin h))
  have he : letterTensorLaur (RingHom.id _) B Y =
      (letterTensorLaur (RingHom.id _) C Y).submatrix e' e' := rfl
  refine ⟨h, X, hh, ?_⟩
  rw [← ho, ← detOrder_submatrix_equiv (letterTensorLaur (RingHom.id _) C Y) e', ← he,
    detOrder_eq_finite hd, detOrder_eq_finite hD]
  rfl

variable {E S : Type*} [DivisionRing E] [DivisionRing S]

omit [Fintype n] [DecidableEq n] in
private theorem rationalLetterPencilLaur_map_coeffs (φ : E →+* S)
    (C : Option ι → Matrix n n (Laur E)) :
    (rationalLetterPencilLaur C).map (mapL (FreeExtension.mapCoeffs φ)) =
      rationalLetterPencilLaur (fun i => (C i).map (mapL φ)) := by
  have hc (x : Laur E) :
      mapL (FreeExtension.mapCoeffs (ι := ι) φ) (mapL FreeExtension.coeffIncl x) =
        mapL FreeExtension.coeffIncl (mapL φ x) :=
    laur_ext fun a => by simp only [coeffL_mapL, FreeExtension.mapCoeffs_coeffIncl]
  refine Matrix.ext fun p q => ?_
  simp only [rationalLetterPencilLaur, evalDivisionPencil, Matrix.map_apply, map_add,
    map_sum, map_mul, mapL_C, FreeExtension.mapCoeffs_letter, hc]

private theorem mapL_id_apply {D : Type*} [DivisionRing D] (x : Laur D) :
    mapL (RingHom.id D) x = x := laur_ext fun _ => rfl

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype n] [DecidableEq n] in
private theorem letterTensorLaur_map_coeffs (φ : E →+* S)
    (C : Option ι → Matrix n n (Laur E)) {h : ℕ} (Y : Option ι → Matrix (Fin h) (Fin h) E) :
    (letterTensorLaur (RingHom.id _) C Y).map (mapL φ) =
      letterTensorLaur (RingHom.id _) (fun i => (C i).map (mapL φ)) (fun i => (Y i).map φ) := by
  refine Matrix.ext fun p q => ?_
  simp only [letterTensorLaur, divisionPencilTensor, Matrix.map_apply, map_sum, map_mul,
    mapL_C, mapL_id_apply]

/-- For a pencil with scalar Laurent coefficients the minimizing substitution has scalar values
in the original field. -/
theorem exists_scalarTensorLaur_order_eq (C : Option ι → Matrix n n (Laur k))
    (hC : IsUnit (rationalLetterPencilLaur C)) :
    ∃ (h : ℕ) (X : ι → Matrix (Fin h) (Fin h) k), 0 < h ∧
      detOrder (letterTensorLaur (RingHom.id _) C (optLetter X)) =
        scaleDetOrder h (detOrder (rationalLetterPencilLaur C)) := by
  let φ := constD k 0
  let B := fun i => (C i).map (mapL φ)
  have he := rationalLetterPencilLaur_map_coeffs φ C
  have hB : IsUnit (rationalLetterPencilLaur B) :=
    he ▸ hC.map (mapL (FreeExtension.mapCoeffs φ)).mapMatrix
  obtain ⟨h, X, hh, hX⟩ := exists_letterTensorLaur_order_eq B hB
  refine ⟨h, X, hh, ?_⟩
  rwa [← letterTensorLaur_map_coeffs φ C, ← he, detOrder_mapL, detOrder_mapL] at hX

end

end Counting
