module

public import SchubertCounting.Paper.CountingFixedJoinSchurOrder
public import SchubertCounting.Paper.CountingFixedJoinMatrix

/-! # Fullness at every constant upper join -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E S ι : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] {h : ℕ}

/-- The upper join evaluated with ordinal copy indices. -/
def ordinalJoin (Y B : Option ι → Matrix (Fin h) (Fin h) S) :
    Option ι → Matrix (Fin (h + h)) (Fin (h + h)) S :=
  fun i => (fromBlocks (Y i) (B i) 0 (Y i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

omit [Fintype ι] in
/-- Block-joining with zero constant upper block leaves the constant letter equal to one. -/
theorem ordinalJoin_none (Y B : Option ι → Matrix (Fin h) (Fin h) S)
    (hY : Y none = 1) (hB : B none = 0) : ordinalJoin Y B none = 1 := by
  rw [ordinalJoin, hY, hB, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Reindex the joined evaluation by the two copies of the state space. -/
theorem divisionPencilTensor_ordinalJoin (φ : E →+* S)
    (Y B : Option ι → Matrix (Fin h) (Fin h) S) {s : ℕ}
    (C : Option ι → Matrix (Fin s) (Fin s) E) :
    let e := (Equiv.prodSumDistrib (Fin s) (Fin h) (Fin h)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)
    (divisionPencilTensor φ C (Counting.FixedJoin.ordinalJoin Y B)).submatrix e e =
      fromBlocks (divisionPencilTensor φ C Y) (divisionPencilTensor φ C B) 0
        (divisionPencilTensor φ C Y) := by
  have hAdd (i : Fin h) :
      (finSumFinEquiv.symm (i.addNat h) : Fin h ⊕ Fin h) = Sum.inr i := by
    have he : i.addNat h = Fin.natAdd h i := Fin.ext (by simp [Nat.add_comm])
    rw [he, finSumFinEquiv_symm_apply_natAdd]
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp [divisionPencilTensor, ordinalJoin, Matrix.submatrix_apply,
        Equiv.prodSumDistrib_symm_apply_left,
      Equiv.prodSumDistrib_symm_apply_right]
  all_goals simp [hAdd]

variable [LinearOrder ι] [WellFoundedLT ι]

/-- Every constant upper join preserves the fullness guarantees of the base tuple. -/
theorem PreservesFullness.ordinalJoin (φ : E →+* S)
    (Y B : Option ι → Matrix (Fin h) (Fin h) S) {bound : ℕ}
    (hFull : PreservesFullness φ Y bound) :
    PreservesFullness φ (Counting.FixedJoin.ordinalJoin Y B) bound := by
  intro s hs C hC
  obtain ⟨A, hA⟩ := hFull hs C hC
  let e := (Equiv.prodSumDistrib (Fin s) (Fin h) (Fin h)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)
  have he : (divisionPencilTensor φ C (Counting.FixedJoin.ordinalJoin Y B)).submatrix e e =
      (upperJoinUnit A (divisionPencilTensor φ C B)).val := by
    rw [divisionPencilTensor_ordinalJoin]
    change fromBlocks (divisionPencilTensor φ C Y) (divisionPencilTensor φ C B) 0
      (divisionPencilTensor φ C Y) = fromBlocks A.val (divisionPencilTensor φ C B) 0 A.val
    rw [hA]
  have hU : IsUnit
      ((divisionPencilTensor φ C (Counting.FixedJoin.ordinalJoin Y B)).submatrix e e) := by
    rw [he]
    exact (upperJoinUnit A (divisionPencilTensor φ C B)).isUnit
  have hr := hU.map (Matrix.reindexRingEquiv S e)
  simpa [Matrix.reindexRingEquiv, Matrix.reindex_apply, Matrix.submatrix_submatrix] using hr

end Counting.FixedJoin
