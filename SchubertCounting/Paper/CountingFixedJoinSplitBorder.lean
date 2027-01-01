module

public import SchubertCounting.Paper.CountingFixedJoinCompression
public import SchubertCounting.Paper.CountingFixedJoinSplitPolynomial

/-! # The split ordinary affine polynomial for a scalar border -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MvPolynomial SkewFields

variable {D k J ι : Type*} [DivisionRing D] [Field k]
  [Fintype J] [DecidableEq J] [Fintype ι] {h : ℕ}

section Border

/-- Reindex a split border by its original square and the border rows. -/
def splitBorderIndex (m n J : Type*) (h : ℕ) :
    (((m × J) × Fin h) ⊕ ((n × J) × Fin h)) ≃ (((m ⊕ n) × J) × Fin h) :=
  (Equiv.sumProdDistrib (m × J) (n × J) (Fin h)).symm.trans
    (Equiv.prodCongr (Equiv.sumProdDistrib m n J).symm (Equiv.refl (Fin h)))

/-- A constant border map is split and repeated on each active copy. -/
noncomputable def splitBorderEnd (ρ : D →+* Matrix J J k) {m n : Type*}
    (A : Matrix m n (Laur D)) : Matrix ((m × J) × Fin h) ((n × J) × Fin h) (LaurentSeries k) :=
  Matrix.of fun i j => if i.2 = j.2 then laurToHahn (laurRegularFlat ρ A i.1 j.1) else 0

/-- Splitting and evaluating the affine polynomial of a border gives the ordinary affine
square and constant split end maps. -/
theorem ordinaryAffine_splitBorder (ρ : D →+* Matrix J J k) {m n : Type*}
    (C : Option ι → Matrix m m (Laur D)) (B : Matrix m n (Laur D)) (U : Matrix n m (Laur D)) :
    let e := splitBorderIndex m n J h
    (ordinaryAffine (splitGenericCoeffs ρ (borderPencil C B U 0))
      (splitGenericSlot (h := h))).submatrix e e =
      fromBlocks (ordinaryAffine (splitGenericCoeffs ρ C) (splitGenericSlot (h := h)))
        ((splitBorderEnd (h := h) ρ B).map MvPolynomial.C)
        ((splitBorderEnd (h := h) ρ U).map MvPolynomial.C) 0 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp [ordinaryAffine, Matrix.submatrix_apply, splitGenericCoeffs, splitBorderIndex,
      splitBorderEnd, splitGenericSlot, borderPencil, laurRegularFlat, flatMat]

/-- The determinant order of the split tensor border is its ordinary polynomial Gauss order. -/
theorem gaussOrder_ordinarySplitBorder (ρ : D →+* Matrix J J k) {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (C : Option ι → Matrix m m (Laur D)) (B : Matrix m n (Laur D)) (U : Matrix n m (Laur D)) :
    gaussFun (HahnSeries.addVal ℤ k)
      (fromBlocks (ordinaryAffine (splitGenericCoeffs ρ C) (splitGenericSlot (h := h)))
        ((splitBorderEnd (h := h) ρ B).map MvPolynomial.C)
        ((splitBorderEnd (h := h) ρ U).map MvPolynomial.C) 0).det =
      detOrder (splitLaurentPencil (splitGenericExtend (h := h) (ι := ι) ρ)
        splitGenericTuple (borderPencil C B U 0)) := by
  have h := congrArg Matrix.det (ordinaryAffine_splitBorder (h := h) ρ C B U)
  rw [Matrix.det_submatrix_equiv_self] at h
  rw [← h]
  exact gaussOrder_ordinarySplit ρ (borderPencil C B U 0)

end Border

section Index

variable [LinearOrder ι] [WellFoundedLT ι] [Nonempty J] {bound : ℕ}

/-- The scaled determinant comparison applies to an arbitrary finite state index type. -/
theorem detOrder_splitLaurentPencil_index (ρ : D →+* Matrix J J k)
    (Y : Option ι → Matrix (Fin h) (Fin h) k)
    (hFull : SplitPreservesFullness ρ Y bound) {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Fintype.card m ≤ bound) (C : Option ι → Matrix m m (Laur D))
    {d : ℤ} (hd : IsOrdDet (letterPencilLaur C) d) :
    detOrder (splitLaurentPencil ρ Y C) = ((h * (Fintype.card J * d) : ℤ) : WithTop ℤ) := by
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let ef := Equiv.prodCongr (Equiv.prodCongr e (Equiv.refl J)) (Equiv.refl (Fin h))
  have hd' : IsOrdDet (letterPencilLaur (fun i => (C i).submatrix e e)) d := hd.submatrix e
  have ht : IsOrdDet ((splitLaurentPencil ρ Y C).submatrix ef ef) (h * (Fintype.card J * d)) :=
    detOrder_splitLaurentPencil ρ Y hFull hm (fun i => (C i).submatrix e e) hd'
  rw [← detOrder_submatrix_equiv _ ef, detOrder_eq_finite ht]

/-- Singularity under splitting is independent of the choice of state enumeration. -/
theorem splitLaurentPencil_singular_index (ρ : D →+* Matrix J J k)
    (Y : Option ι → Matrix (Fin h) (Fin h) k) (hh : 0 < h)
    {m : Type*} [Fintype m] [DecidableEq m] (C : Option ι → Matrix m m (Laur D))
    (hC : ¬ IsUnit (letterPencilLaur C)) : ¬ IsUnit (splitLaurentPencil ρ Y C) := by
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let ef := Equiv.prodCongr (Equiv.prodCongr e (Equiv.refl J)) (Equiv.refl (Fin h))
  have hc' : ¬ IsUnit (letterPencilLaur (fun i => (C i).submatrix e e)) := by
    apply detOrder_eq_top_iff.mp
    change detOrder ((letterPencilLaur C).submatrix e e) = ⊤
    rw [detOrder_submatrix_equiv, detOrder_eq_top_iff]
    exact hC
  have hOut : ¬ IsUnit ((splitLaurentPencil ρ Y C).submatrix ef ef) :=
    splitLaurentPencil_singular ρ Y hh (fun i => (C i).submatrix e e) hc'
  intro hu
  apply hOut
  exact hu.map (Matrix.reindexRingEquiv _ ef.symm)

end Index

end Counting.FixedJoin
