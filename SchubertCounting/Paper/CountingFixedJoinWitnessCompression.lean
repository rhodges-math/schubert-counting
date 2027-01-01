module

public import SchubertCounting.Paper.CountingFixedJoinCompression
public import SchubertCounting.Paper.CountingCoeffPathIdentity

/-! # Integral affine witnesses and their specialization -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E S ι m p q : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m] {h bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- Fullness up to the denominator size preserves invertibility at the fixed tuple. -/
theorem isUnit_letterTensorLaur_of_fullness (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hm : Fintype.card m ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (hC : IsUnit (letterPencilLaur C)) :
    IsUnit (letterTensorLaur φ C Y) := by
  obtain ⟨d, hd⟩ := exists_isOrdDet hC
  have he := letterTensorOrder_eq_of_fullness φ Y hY hFull hm C hd
  by_contra hn
  rw [detOrder_eq_top_iff.mpr hn] at he
  exact WithTop.top_ne_coe he

/-- An integral rectangular output remains integral at a fixed tuple. The fullness
bound counts states of the denominator, independently of the dimensions of the ends. -/
theorem isIntMat_fixedTuple_output (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hm : Fintype.card m ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (J : (Matrix m m (Laur G))ˣ) (hJ : J.val = letterPencilLaur C)
    (A : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (hA : A.val = letterTensorLaur φ C Y)
    (hInt : IsIntMat (U.map inc * (J⁻¹).val * V.map inc)) :
    IsIntMat (rankKronR (h := h) (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ))) := by
  classical
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let eT := Equiv.prodCongr e (Equiv.refl (Fin h))
  let C' := fun i => (C i).submatrix e e
  let J' := J.map (Matrix.reindexRingEquiv (Laur G) e.symm).toMonoidHom
  let A' := A.map (Matrix.reindexRingEquiv (Laur S) eT.symm).toMonoidHom
  have hJ' : J'.val = letterPencilLaur C' := by
    change J.val.submatrix e e = _
    rw [hJ]
    rfl
  have hA' : A'.val = letterTensorLaur φ C' Y := by
    change A.val.submatrix eT eT = _
    rw [hA]
    rfl
  intro i j
  let r : Unit → p := fun _ => i.1
  let c : Unit → q := fun _ => j.1
  let rT : Unit × Fin h → p × Fin h := fun t => (r t.1, t.2)
  let cT : Unit × Fin h → q × Fin h := fun t => (c t.1, t.2)
  let U' := U.submatrix r e
  let V' := V.submatrix e c
  have hGen : U'.map inc * (J'⁻¹).val * V'.map inc =
      (U.map inc * (J⁻¹).val * V.map inc).submatrix r c := by
    change (U.map inc).submatrix r e * (J⁻¹).val.submatrix e e * (V.map inc).submatrix e c = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  obtain ⟨P, Q, B, hP, hQ, hC, hRed, hB, hJB, hOut⟩ :=
    letterPencilLaur_normalize_with_output C' U' V' J' hJ'
  have hEval := hFull hm (fun f => redMat (P * C' f * Q)) hRed
  have hGenInt : IsIntMat (U'.map inc * (J'⁻¹).val * V'.map inc) := by
    rw [hGen]
    exact fun a b => hInt (r a) (c b)
  have hIntegral := isIntMat_tensOutput_of_normalized φ C' U' V' P Q hP hQ hC Y hY
    (hY0.symm ▸ isUnit_one) hEval A' hA' hB hJB (hOut ▸ hGenInt)
  have hEvalOut :
      rankKronR (h := h) (U'.map (mapL φ)) * (A'⁻¹).val * rankKronR (V'.map (mapL φ)) =
        (rankKronR (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ))).submatrix rT cT := by
    change (rankKronR (U.map (mapL φ))).submatrix rT eT * (A⁻¹).val.submatrix eT eT *
      (rankKronR (V.map (mapL φ))).submatrix eT cT = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hEvalOut] at hIntegral
  exact hIntegral ((), i.2) ((), j.2)

end Counting.FixedJoin
