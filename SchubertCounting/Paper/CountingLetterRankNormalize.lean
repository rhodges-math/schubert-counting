module

public import SchubertCounting.Paper.CountingLetterRankLaurent
public import SchubertCounting.Paper.CountingRankOptEnlarge

/-! # Normalizing a full Laurent pencil

For an integral Laurent pencil with singular reduction, the last-letter formula
provides coefficient subspaces of positive defect. Scaling their adapted bases
retains integrality and decreases the determinant order. Iterating this decrease
gives integral coefficients with full reduction.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

noncomputable section

variable {E ι : Type*} [DivisionRing E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {s : ℕ}

private theorem redLetterPencil_defect (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (hs : ¬ IsUnit (evalDivisionPencil MNSeries.C (fun i => redMat (C i)) magnusLetter)) :
    ∃ U : Submodule Eᵐᵒᵖ (Fin s → E),
      finrank Eᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) < finrank Eᵐᵒᵖ U := by
  have h := letterNullity_series (0 : ι → ℤ) (fun i => redMat (C i))
  obtain ⟨U, hU⟩ := h.1
  change (rightNullity (evalDivisionPencil MNSeries.C (fun i => redMat (C i)) magnusLetter) : ℤ) =
    finrank Eᵐᵒᵖ U - finrank Eᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) at hU
  have hpos : rightNullity
      (evalDivisionPencil MNSeries.C (fun i => redMat (C i)) magnusLetter) ≠ 0 :=
    fun hzero => hs ((isUnit_iff_rightNullity_eq_zero _).mpr hzero)
  exact ⟨U, by omega⟩

private theorem letterPencilLaur_normalize_nat (d : ℕ)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) (hC : ∀ i, IsIntMat (C i))
    (hd : IsOrdDet (letterPencilLaur C) (d : ℤ)) :
    ∃ P Q : Matrix (Fin s) (Fin s) (Laur E), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * C i * Q)) ∧
      IsUnit (evalDivisionPencil MNSeries.C (fun i => redMat (P * C i * Q)) magnusLetter) := by
  induction d using Nat.strong_induction_on generalizing C with
  | ind d ih =>
    by_cases hr : IsUnit (evalDivisionPencil MNSeries.C (fun i => redMat (C i)) magnusLetter)
    · exact ⟨1, 1, isUnit_one, isUnit_one, by simpa, by simpa⟩
    obtain ⟨U, hU⟩ := redLetterPencil_defect C hr
    obtain ⟨Q, T, P, hQ, hT, hPT, hC'⟩ := exists_enlarge C hC U
    have hP := hT.inv hPT
    let C' : Option ι → Matrix (Fin s) (Fin s) (Laur E) := fun i => P * C i * Q
    have hdec := ((hP.mapL (φ := MNSeries.C)).mul hd).mul (hQ.mapL (φ := MNSeries.C))
    rw [← letterPencilLaur_change] at hdec
    let d' : ℤ := -(-(finrank Eᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) : ℤ)) +
      d - finrank Eᵐᵒᵖ U
    change IsOrdDet (letterPencilLaur C') d' at hdec
    have hnonneg := hdec.nonneg (isIntMat_letterPencilLaur C' hC')
    have hlt : d'.toNat < d := by
      dsimp [d'] at hnonneg ⊢
      omega
    have hd' : IsOrdDet (letterPencilLaur C') (d'.toNat : ℤ) := by
      rwa [Int.toNat_of_nonneg hnonneg]
    obtain ⟨P', Q', hP', hQ', hint, hfull⟩ := ih _ hlt C' hC' hd'
    refine ⟨P' * P, Q * Q', hP'.mul hP.isUnit, hQ.isUnit.mul hQ', ?_, ?_⟩
    · simpa only [C', Matrix.mul_assoc] using hint
    · simpa only [C', Matrix.mul_assoc] using hfull

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem exists_int_left_scale (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) :
    ∃ P : Matrix (Fin s) (Fin s) (Laur E), IsUnit P ∧ ∀ i, IsIntMat (P * C i) := by
  let f : Option ι × Fin s × Fin s → ℤ := fun (l, i, j) => -ordZ (C l i j)
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  refine ⟨diagonal (fun _ => piPow b), isUnit_piPow_diag b, ?_⟩
  intro l i j a ha
  rw [Matrix.diagonal_mul, coeffL_piPow_mul]
  have hbound : -ordZ (C l i j) ≤ b := hb ⟨(l, i, j), rfl⟩
  exact coeffL_lt_ordZ (by omega)

/-- A full last-group Laurent pencil admits invertible coefficient base changes
with integral coefficients and a full reduced pencil. -/
theorem letterPencilLaur_normalize (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (hC : IsUnit (letterPencilLaur C)) :
    ∃ P Q : Matrix (Fin s) (Fin s) (Laur E), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * C i * Q)) ∧
      IsUnit (evalDivisionPencil MNSeries.C (fun i => redMat (P * C i * Q)) magnusLetter) := by
  obtain ⟨P, hP, hint⟩ := exists_int_left_scale C
  let C' := fun i => P * C i
  let φ : Laur E →+* Laur (MNSeries (CostGroup ι 0) E) := mapL MNSeries.C
  have hscale : letterPencilLaur C' = P.map φ * letterPencilLaur C := by
    simpa only [C', Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)] using
      letterPencilLaur_change C P 1
  have hunit : IsUnit (letterPencilLaur C') := by
    rw [hscale]
    exact (hP.map φ.mapMatrix).mul hC
  obtain ⟨d, hd⟩ := exists_isOrdDet hunit
  have hnonneg := hd.nonneg (isIntMat_letterPencilLaur C' hint)
  obtain ⟨P', Q, hP', hQ, hInt, hFull⟩ := letterPencilLaur_normalize_nat d.toNat C' hint
    (by rwa [Int.toNat_of_nonneg hnonneg])
  refine ⟨P' * P, Q, hP'.mul hP, hQ, ?_, ?_⟩
  · simpa only [C', Matrix.mul_assoc] using hInt
  · simpa only [C', Matrix.mul_assoc] using hFull

end

end Counting
