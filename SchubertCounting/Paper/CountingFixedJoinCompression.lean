module

public import SchubertCounting.Paper.CountingFixedJoinSchurOrder
public import SchubertCounting.Paper.CountingCoeffCompressNormalize

/-! # Compression of a normalized scalar output at a fixed tuple -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Border

variable {E S ι m n : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- Evaluation on the generic letters respects a border by constant end maps. -/
theorem letterPencilLaur_border (C : Option ι → Matrix m m (Laur E))
    (B : Matrix m n (Laur E)) (U : Matrix n m (Laur E)) (Z : Matrix n n (Laur E)) :
    letterPencilLaur (borderPencil C B U Z) =
      fromBlocks (letterPencilLaur C) (B.map inc) (U.map inc) (Z.map inc) := by
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [letterPencilLaur, evalDivisionPencil, borderPencil]

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem tensorBorderBlock_of_one (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : Y none = 1)
    (M : Matrix m n (Laur E)) :
    tensorBorderBlock (mapL φ) M ((Y none).map MNSeries.C) = rankKronR (M.map (mapL φ)) := by
  rw [hY, Matrix.map_one _ (map_zero _) (map_one _)]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i.2 = j.2
  · simp [tensorBorderBlock, rankKronR, Matrix.one_apply, hij]
  · simp [tensorBorderBlock, rankKronR, Matrix.one_apply, hij]

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- Evaluation at a tuple with identity constant letter groups the border by copies. -/
theorem letterTensorLaur_border (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : Y none = 1)
    (C : Option ι → Matrix m m (Laur E))
    (B : Matrix m n (Laur E)) (U : Matrix n m (Laur E)) (Z : Matrix n n (Laur E)) :
    (letterTensorLaur φ (borderPencil C B U Z) Y).submatrix
      (Equiv.sumProdDistrib m n (Fin h)).symm (Equiv.sumProdDistrib m n (Fin h)).symm =
      fromBlocks (letterTensorLaur φ C Y)
        (rankKronR (B.map (mapL φ))) (rankKronR (U.map (mapL φ))) (rankKronR (Z.map (mapL φ))) := by
  unfold letterTensorLaur
  rw [divisionPencilTensor_borderPencil, tensorBorderBlock_of_one φ Y hY B,
    tensorBorderBlock_of_one φ Y hY U, tensorBorderBlock_of_one φ Y hY Z]

end Border

section Order

variable {E S ι m : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h bound : ℕ}

/-- The fixed tuple comparison also applies to a pencil with any finite state index type. -/
theorem letterTensorOrder_eq_of_fullness [Fintype m] [DecidableEq m]
    (φ : E →+* S) (Y : Option ι → Matrix (Fin h) (Fin h) S)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hm : Fintype.card m ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) {d : ℤ} (hd : IsOrdDet (letterPencilLaur C) d) :
    detOrder (letterTensorLaur φ C Y) = ((h * d : ℤ) : WithTop ℤ) := by
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let e' := Equiv.prodCongr e (Equiv.refl (Fin h))
  have hd' : IsOrdDet (letterPencilLaur (fun k => (C k).submatrix e e)) d := hd.submatrix e
  have ht := letterTensorOrder_of_preservesFullness φ Y hY hFull hm _ hd'
  have ht' : IsOrdDet ((letterTensorLaur φ C Y).submatrix e' e') (h * d) := ht
  rw [← detOrder_submatrix_equiv _ e', detOrder_eq_finite ht']

end Order

section Compression

variable {E S ι : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h s bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- An integral scalar output with invertible reduction stays an integral unit at a
fixed central tuple that preserves fullness up through the size of its border. -/
theorem isIntUnit_fixedTuple_output (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hs : s + 1 ≤ bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (U : Matrix Unit (Fin s) (Laur E)) (V : Matrix (Fin s) Unit (Laur E))
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = letterPencilLaur C)
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S))ˣ)
    (hA : A.val = letterTensorLaur φ C Y)
    (hJOut : IsIntUnit (U.map inc * (J⁻¹).val * V.map inc)) :
    IsIntUnit (rankKronR (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ))) := by
  let UT := rankKronR (h := h) (U.map (mapL φ))
  let VT := rankKronR (h := h) (V.map (mapL φ))
  let out := UT * (A⁻¹).val * VT
  obtain ⟨d, hd⟩ := exists_isOrdDet J.isUnit
  have hd₀ : IsOrdDet (letterPencilLaur C) d := hJ ▸ hd
  obtain ⟨P, Q, B, hP, hQ, hC, hRed, hB, hJB, hOut⟩ :=
    letterPencilLaur_normalize_with_output C U V J hJ
  have hEval := hFull (by omega : s ≤ bound) (fun k => redMat (P * C k * Q)) hRed
  have hAOrd : IsOrdDet A.val (h * d) :=
    hA.symm ▸ letterTensorOrder_eq φ C hd₀ Y hY hP hQ hC hRed hEval
  have hInt : IsIntMat out := isIntMat_tensOutput_of_normalized φ C U V P Q hP hQ hC
    Y hY (hY0.symm ▸ isUnit_one) hEval A hA hB hJB (hOut ▸ hJOut.1)
  let Cb := borderPencil C V U (0 : Matrix Unit Unit (Laur E))
  have hBorder : detOrder (letterPencilLaur Cb) = (d : WithTop ℤ) := by
    unfold Cb
    rw [letterPencilLaur_border, ← hJ, Matrix.map_zero _ (map_zero _),
      detOrder_inverse_border J hd, detOrder_eq_zero_of_intUnit hJOut, add_zero]
  have hBorderUnit : IsUnit (letterPencilLaur Cb) := by
    by_contra hn
    rw [detOrder_eq_top_iff.mpr hn] at hBorder
    exact WithTop.top_ne_coe hBorder
  obtain ⟨d', hd'⟩ := exists_isOrdDet hBorderUnit
  have hdd : d' = d := WithTop.coe_eq_coe.mp ((detOrder_eq_finite hd').symm.trans hBorder)
  have hBOrd : IsOrdDet (letterPencilLaur Cb) d := hdd ▸ hd'
  have hsize : Fintype.card (Fin s ⊕ Unit) ≤ bound := by simpa using hs
  have hNewBorder := letterTensorOrder_eq_of_fullness φ Y hY hFull hsize Cb hBOrd
  rw [← detOrder_submatrix_equiv _ (Equiv.sumProdDistrib (Fin s) Unit (Fin h)).symm] at hNewBorder
  unfold Cb at hNewBorder
  rw [letterTensorLaur_border φ Y hY0, ← hA, Matrix.map_zero _ (map_zero _)] at hNewBorder
  have hZ : rankKronR (h := h) (0 : Matrix Unit Unit (Laur S)) = 0 := by
    refine Matrix.ext fun _ _ => ?_
    simp [rankKronR]
  rw [hZ, detOrder_inverse_border A hAOrd] at hNewBorder
  change ((h * d : ℤ) : WithTop ℤ) + detOrder out = _ at hNewBorder
  have hOutUnit : IsUnit out := by
    by_contra hn
    rw [detOrder_eq_top_iff.mpr hn, add_top] at hNewBorder
    exact WithTop.top_ne_coe hNewBorder
  obtain ⟨dOut, hdOut⟩ := exists_isOrdDet hOutUnit
  rw [detOrder_eq_finite hdOut, ← WithTop.coe_add, WithTop.coe_eq_coe] at hNewBorder
  have hz : dOut = 0 := by omega
  exact (isOrdDet_zero_iff hInt).mp (hz ▸ hdOut)

end Compression

end Counting.FixedJoin
