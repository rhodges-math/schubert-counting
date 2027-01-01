module

public import SchubertCounting.Paper.CountingLetterRankNormalize
public import SchubertCounting.Paper.CountingLetterRankTensorLaurent
public import SchubertCounting.Paper.CountingDetOrder

/-! # Order comparisons for substitutions in the last group

Normalization makes all substituted coefficient matrices integral. A substitution
which keeps the reduced pencil full attains the order of the original pencil
times the tensor size. Singularity is preserved in the other direction by the
rank bound.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {E S ι : Type*} [DivisionRing E] [DivisionRing S] [Fintype ι] [LinearOrder ι]
  [WellFoundedLT ι] {s h : ℕ}

private theorem normalizer_order_sum {C : Option ι → Matrix (Fin s) (Fin s) (Laur E)}
    {P Q : Matrix (Fin s) (Fin s) (Laur E)} {p q d : ℤ} (hp : IsOrdDet P p)
    (hq : IsOrdDet Q q) (hd : IsOrdDet (letterPencilLaur C) d)
    (hint : ∀ i, IsIntMat (P * C i * Q))
    (hred : IsUnit (evalDivisionPencil MNSeries.C (fun i => redMat (P * C i * Q)) magnusLetter)) :
    p + d + q = 0 := by
  have hprod := ((hp.mapL (φ := MNSeries.C)).mul hd).mul (hq.mapL (φ := MNSeries.C))
  rw [← letterPencilLaur_change] at hprod
  have hI := isIntMat_letterPencilLaur (fun i => P * C i * Q) hint
  have hR : IsUnit (redMat (letterPencilLaur (fun i => P * C i * Q))) := by
    rwa [redMat_letterPencilLaur _ hint]
  exact isOrdDet_unique hprod (isIntUnit_of_isUnit_redMat hI hR).isOrdDet

/-- An arbitrary constant central substitution cannot lower the normalized order. -/
theorem letterTensorOrder_ge (φ : E →+* S) (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    {d : ℤ} (hd : IsOrdDet (letterPencilLaur C) d) (Y : Option ι → Matrix (Fin h) (Fin h) S)
    (hY : ∀ i p q c, Commute (Y i p q) (φ c)) :
    ((h * d : ℤ) : WithTop ℤ) ≤ detOrder (letterTensorLaur φ C Y) := by
  by_cases hUnit : IsUnit (letterTensorLaur φ C Y)
  · obtain ⟨P, Q, hP, hQ, hint, hred⟩ := letterPencilLaur_normalize C hd.isUnit
    obtain ⟨p, hp⟩ := exists_isOrdDet hP
    obtain ⟨q, hq⟩ := exists_isOrdDet hQ
    obtain ⟨a, ha⟩ := exists_isOrdDet hUnit
    have hsum := normalizer_order_sum hp hq hd hint hred
    have hsum' : (h : ℤ) * p + h * d + h * q = 0 := by
      rw [← mul_add, ← mul_add, hsum, mul_zero]
    have hpY := (hp.mapL (φ := φ)).kronId (h := h)
    have hqY := (hq.mapL (φ := φ)).kronId (h := h)
    have hprod := (hpY.mul ha).mul hqY
    rw [← letterTensorLaur_change φ C Y hY P Q] at hprod
    have hnonneg := hprod.nonneg (isIntMat_letterTensorLaur φ _ Y hint)
    rw [detOrder_eq_finite ha, WithTop.coe_le_coe]
    omega
  · rw [detOrder_eq_top_iff.mpr hUnit]
    exact le_top

/-- A substitution full on the normalized reduction attains the scaled determinant order. -/
theorem letterTensorOrder_eq (φ : E →+* S) (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    {d : ℤ} (hd : IsOrdDet (letterPencilLaur C) d) (Y : Option ι → Matrix (Fin h) (Fin h) S)
    (hY : ∀ i p q c, Commute (Y i p q) (φ c)) {P Q : Matrix (Fin s) (Fin s) (Laur E)}
    (hP : IsUnit P) (hQ : IsUnit Q) (hint : ∀ i, IsIntMat (P * C i * Q))
    (hred : IsUnit (evalDivisionPencil MNSeries.C (fun i => redMat (P * C i * Q)) magnusLetter))
    (hEval : IsUnit (divisionPencilTensor φ (fun i => redMat (P * C i * Q)) Y)) :
    IsOrdDet (letterTensorLaur φ C Y) (h * d) := by
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨q, hq⟩ := exists_isOrdDet hQ
  have hsum := normalizer_order_sum hp hq hd hint hred
  have hsum' : (h : ℤ) * p + h * d + h * q = 0 := by
    rw [← mul_add, ← mul_add, hsum, mul_zero]
  have hInt := isIntMat_letterTensorLaur φ _ Y hint
  rw [← redMat_letterTensorLaur φ _ Y hint] at hEval
  have hI := isIntUnit_of_isUnit_redMat hInt hEval
  rw [letterTensorLaur_change φ C Y hY P Q] at hI
  have hpY := (hp.mapL (φ := φ)).kronId (h := h)
  have hqY := (hq.mapL (φ := φ)).kronId (h := h)
  have hUnit := isUnit_of_mul_mul hpY.isUnit hqY.isUnit hI.isUnit
  obtain ⟨a, ha⟩ := exists_isOrdDet hUnit
  have heq := isOrdDet_unique ((hpY.mul ha).mul hqY) hI.isOrdDet
  rwa [show h * d = a by omega]

/-- A singular last-group pencil remains singular at every positive-size central substitution. -/
theorem letterTensorLaur_singular (φ : E →+* S) (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (hC : ¬ IsUnit (letterPencilLaur C)) (Y : Option ι → Matrix (Fin h) (Fin h) S) (hh : 0 < h)
    (hY : ∀ i p q c, Commute (Y i p q) (φ c)) : ¬ IsUnit (letterTensorLaur φ C Y) := by
  intro hEval
  have hrank := letterTensor_rank_le
    ((LetterCoefficients.costSeries (0 : ι → ℤ)).outer (H := Multiplicative ℤ))
    (mapL φ) C (fun i => (Y i).map MNSeries.C) (fun i p q c => by
      change Commute (MNSeries.C (Y i p q)) (mapL φ c)
      apply laur_ext
      intro a
      rw [coeffL_C_mul, coeffL_mul_C, coeffL_mapL]
      exact (hY i p q (coeffL c a)).eq)
  change rightRank (letterTensorLaur φ C Y) ≤ rightRank (letterPencilLaur C) * h at hrank
  have hn : rightNullity (letterPencilLaur C) ≠ 0 :=
    fun hzero => hC ((isUnit_iff_rightNullity_eq_zero _).mpr hzero)
  have hl := rightRank_add_rightNullity (letterPencilLaur C)
  rw [Fintype.card_fin] at hl
  have hr := rightRank_add_rightNullity (letterTensorLaur φ C Y)
  rw [(isUnit_iff_rightNullity_eq_zero _).mp hEval, Nat.add_zero, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hr
  rw [hr] at hrank
  have hsmall := Nat.le_of_mul_le_mul_right hrank hh
  omega

end

end Counting
