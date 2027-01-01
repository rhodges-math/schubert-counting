module

public import SchubertCounting.Paper.CountingCoeffCompressShift
public import SchubertCounting.Paper.CountingLetterRankNormalize

/-!
# Normalizing and moving the two ends

The Laurent base changes that make the pencil integral with full reduction preserve its
output once they are absorbed into the two end maps.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E ι p : Type*} [DivisionRing E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {s : ℕ}

local notation "FreeSeries" => MNSeries (CostGroup ι 0) E

private theorem inverse_basis_change {R : Type*} [Monoid R] (P Q L : Rˣ) (B : R)
    (h : (P : R) * L * Q * B = 1) : (↑L⁻¹ : R) = Q * B * P := by
  have h' : (L : R) * (Q * B * P) = 1 := calc
    _ = (↑P⁻¹ : R) * ((P : R) * L * Q * B) * P := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = 1 := by rw [h, mul_one, Units.inv_mul]
  calc
    _ = (↑L⁻¹ : R) * (↑L * (Q * B * P)) := by rw [h', mul_one]
    _ = _ := by rw [Units.inv_mul_cancel_left]

/-- Invertible coefficient changes cancel in an affine output when carried into the two ends. -/
theorem letterPencilLaur_output_change
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) (U : Matrix p (Fin s) (Laur E))
    (V : Matrix (Fin s) p (Laur E)) (A : (Matrix (Fin s) (Fin s) (Laur FreeSeries))ˣ)
    (hA : ↑A = letterPencilLaur C) {P Q : Matrix (Fin s) (Fin s) (Laur E)}
    (hP : IsUnit P) (hQ : IsUnit Q) {B : Matrix (Fin s) (Fin s) (Laur FreeSeries)}
    (hAB : letterPencilLaur (fun f => P * C f * Q) * B = 1) :
    U.map (mapL MNSeries.C) * (↑A⁻¹ : Matrix _ _ (Laur FreeSeries)) * V.map (mapL MNSeries.C) =
      (U * Q).map (mapL MNSeries.C) * B * (P * V).map (mapL MNSeries.C) := by
  obtain ⟨P₀, rfl⟩ := hP
  obtain ⟨Q₀, rfl⟩ := hQ
  let φ := mapL (MNSeries.C : E →+* FreeSeries)
  let P₁ := Units.map φ.mapMatrix.toMonoidHom P₀
  let Q₁ := Units.map φ.mapMatrix.toMonoidHom Q₀
  have hpq : (↑P₁ : Matrix (Fin s) (Fin s) (Laur FreeSeries)) *
      (↑A : Matrix (Fin s) (Fin s) (Laur FreeSeries)) *
      (↑Q₁ : Matrix (Fin s) (Fin s) (Laur FreeSeries)) * B = 1 := by
    change (↑P₀ : Matrix (Fin s) (Fin s) (Laur E)).map φ *
      (↑A : Matrix (Fin s) (Fin s) (Laur FreeSeries)) *
      (↑Q₀ : Matrix (Fin s) (Fin s) (Laur E)).map φ * B = 1
    rw [hA, ← letterPencilLaur_change]
    exact hAB
  rw [inverse_basis_change P₁ Q₁ A B hpq]
  change U.map φ * ((↑Q₀ : Matrix (Fin s) (Fin s) (Laur E)).map φ * B *
    (↑P₀ : Matrix (Fin s) (Fin s) (Laur E)).map φ) * V.map φ =
      (U * (↑Q₀ : Matrix (Fin s) (Fin s) (Laur E))).map φ * B *
      ((↑P₀ : Matrix (Fin s) (Fin s) (Laur E)) * V).map φ
  rw [Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

/-- The normalization of a full Laurent pencil is obtained by changes of bases and preserves
the affine output, with its corresponding left and right end maps. -/
theorem letterPencilLaur_normalize_with_output
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) (U : Matrix p (Fin s) (Laur E))
    (V : Matrix (Fin s) p (Laur E)) (A : (Matrix (Fin s) (Fin s) (Laur FreeSeries))ˣ)
    (hA : ↑A = letterPencilLaur C) :
    ∃ (P Q : Matrix (Fin s) (Fin s) (Laur E)) (B : Matrix (Fin s) (Fin s) (Laur FreeSeries)),
      IsUnit P ∧ IsUnit Q ∧ (∀ f, IsIntMat (P * C f * Q)) ∧
      IsUnit (evalDivisionPencil MNSeries.C (fun f => redMat (P * C f * Q)) magnusLetter) ∧
      IsIntMat B ∧ letterPencilLaur (fun f => P * C f * Q) * B = 1 ∧
      U.map (mapL MNSeries.C) * (↑A⁻¹ : Matrix _ _ (Laur FreeSeries)) * V.map (mapL MNSeries.C) =
        (U * Q).map (mapL MNSeries.C) * B * (P * V).map (mapL MNSeries.C) := by
  obtain ⟨P, Q, hP, hQ, hint, hRed⟩ := letterPencilLaur_normalize C ⟨A, hA⟩
  let C' := fun f => P * C f * Q
  have hred : IsUnit (redMat (letterPencilLaur C')) := by
    rw [redMat_letterPencilLaur C' hint]
    exact hRed
  obtain ⟨-, B, hB, hAB, -⟩ :=
    isIntUnit_of_isUnit_redMat (isIntMat_letterPencilLaur C' hint) hred
  refine ⟨P, Q, B, hP, hQ, hint, hRed, hB, hAB, ?_⟩
  exact letterPencilLaur_output_change C U V A hA hP hQ hAB

/-- A full tensor point of the normalized reduction preserves the integrality of the
original affine output. The two basis changes cancel between the copied ends and inverse. -/
theorem isIntMat_tensOutput_of_normalized {S : Type*} [DivisionRing S] {h : ℕ}
    [Fintype p] [DecidableEq p] (ψ : E →+* S)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) (U : Matrix p (Fin s) (Laur E))
    (V : Matrix (Fin s) p (Laur E)) (P Q : Matrix (Fin s) (Fin s) (Laur E))
    (hP : IsUnit P) (hQ : IsUnit Q) (hC : ∀ f, IsIntMat (P * C f * Q))
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : ∀ i a b c, Commute (Y i a b) (ψ c))
    (h0 : IsUnit (Y none))
    (hFull : IsUnit (divisionPencilTensor ψ (fun f => redMat (P * C f * Q)) Y))
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S))ˣ)
    (hA : ↑A = letterTensorLaur ψ C Y)
    {B : Matrix (Fin s) (Fin s) (Laur FreeSeries)} (hB : IsIntMat B)
    (hAB : letterPencilLaur (fun f => P * C f * Q) * B = 1)
    (hOut : IsIntMat ((U * Q).map (mapL MNSeries.C) * B * (P * V).map (mapL MNSeries.C))) :
    IsIntMat (rankKronR (U.map (mapL ψ)) *
      (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S)) * rankKronR (V.map (mapL ψ))) := by
  let C₀ := fun f => P * C f * Q
  have hRed : IsUnit (redMat (letterTensorLaur ψ C₀ Y)) := by
    rw [redMat_letterTensorLaur ψ C₀ Y hC]
    exact hFull
  obtain ⟨-, T, hT, hLT, -⟩ :=
    isIntUnit_of_isUnit_redMat (isIntMat_letterTensorLaur ψ C₀ Y hC) hRed
  obtain ⟨dₚ, hp⟩ := exists_isOrdDet hP
  obtain ⟨d_q, hq⟩ := exists_isOrdDet hQ
  obtain ⟨p₀, hp₀⟩ := ((hp.mapL (φ := ψ)).kronId (h := h)).isUnit
  obtain ⟨q₀, hq₀⟩ := ((hq.mapL (φ := ψ)).kronId (h := h)).isUnit
  have hBasis : (↑p₀ : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S)) *
      (↑A : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S)) *
      (↑q₀ : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S)) * T = 1 := by
    rw [hp₀, hA, hq₀, ← letterTensorLaur_change ψ C Y hY P Q]
    exact hLT
  have hInv := inverse_basis_change p₀ q₀ A T hBasis
  have hU : rankKronR (h := h) ((U * Q).map (mapL ψ)) =
      rankKronR (h := h) (U.map (mapL ψ)) *
        (↑q₀ : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S)) := by
    rw [Matrix.map_mul, ← kronR_mul_kronR, hq₀]
    rfl
  have hV : rankKronR (h := h) ((P * V).map (mapL ψ)) =
      (↑p₀ : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S)) *
        rankKronR (h := h) (V.map (mapL ψ)) := by
    rw [Matrix.map_mul, ← kronR_mul_kronR, hp₀]
    rfl
  have ht := isIntMat_laurOutput_at_tensor ψ C₀ (U * Q) (P * V) hC Y hY h0 hB hAB hOut hT hLT
  rw [hInv]
  simpa only [hU, hV, Matrix.mul_assoc] using ht

end Counting
