module

public import SchubertCounting.Paper.CountingFixedJoinWitnessCompression
public import SchubertCounting.Paper.CountingFixedJoinCompressionProfile

/-! # Reflecting integrality from a full split evaluation -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E S ι m p q : Type} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m] {h bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- At a substitution that preserves fullness through the scalar borders, an integral
rectangular output reflects integrality of its generic Laurent coefficients. -/
theorem isIntMat_of_intMat_fixedTuple_output (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1) (hh : 0 < h)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hm : Fintype.card m + 1 ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (J : (Matrix m m (Laur G))ˣ) (hJ : J.val = letterPencilLaur C)
    (A : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (hA : A.val = letterTensorLaur φ C Y)
    (hInt : IsIntMat
        (rankKronR (h := h) (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ)))) :
    IsIntMat (U.map inc * (J⁻¹).val * V.map inc) := by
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
  let r : Unit → p := fun _ => i
  let c : Unit → q := fun _ => j
  let rT : Unit × Fin h → p × Fin h := fun t => (r t.1, t.2)
  let cT : Unit × Fin h → q × Fin h := fun t => (c t.1, t.2)
  let U' := U.submatrix r e
  let V' := V.submatrix e c
  let Z : Matrix Unit Unit (Laur G) := U'.map inc * (J'⁻¹).val * V'.map inc
  let W : Matrix (Unit × Fin h) (Unit × Fin h) (Laur S) :=
    rankKronR (U'.map (mapL φ)) * (A'⁻¹).val * rankKronR (V'.map (mapL φ))
  have hGen : Z = (U.map inc * (J⁻¹).val * V.map inc).submatrix r c := by
    change (U.map inc).submatrix r e * (J⁻¹).val.submatrix e e * (V.map inc).submatrix e c = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hEvalOut : W =
      (rankKronR (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ))).submatrix rT cT := by
    change (rankKronR (U.map (mapL φ))).submatrix rT eT * (A⁻¹).val.submatrix eT eT *
      (rankKronR (V.map (mapL φ))).submatrix eT cT = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hW : IsIntMat W := by
    rw [hEvalOut]
    exact fun a b => hInt (rT a) (cT b)
  have hProf := fixedTuple_output_profile φ Y hY0 hY hFull hm C' U' V' J' hJ' A' hA'
  change (Z = 0 ∧ W = 0) ∨ Z ≠ 0 ∧ IsUnit (laurCoeffMat W (ordZ (Z () ()))) ∧ _ at hProf
  have hEntry := congrArg (fun M : Matrix Unit Unit (Laur G) => M () ()) hGen
  change Z () () = (U.map inc * (J⁻¹).val * V.map inc) i j at hEntry
  rw [← hEntry]
  rcases hProf with ⟨hZ, -⟩ | ⟨hZ, hLead, -⟩
  · rw [hZ, Matrix.zero_apply]
    exact isIntL_zero
  · have hn : Z () () ≠ 0 := fun hz => hZ (Matrix.ext fun ⟨⟩ ⟨⟩ => hz)
    apply (isIntL_iff_ordZ hn).mpr
    by_contra hb
    have hneg : ordZ (Z () ()) < 0 := lt_of_not_ge hb
    have : Nonempty (Unit × Fin h) := ⟨((), ⟨0, hh⟩)⟩
    have hz : laurCoeffMat W (ordZ (Z () ())) = 0 :=
      Matrix.ext fun a b => hW a b _ hneg
    exact not_isUnit_zero (hz ▸ hLead)

end Counting.FixedJoin
