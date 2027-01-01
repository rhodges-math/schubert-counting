module

public import SchubertCounting.Paper.CountingSchubertTransverseBoundary
public import SchubertCounting.Paper.CountingShears

/-! # Schubert closure equations on the pivot chart of the open cell -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert SchubertIntersections
open FlagVarieties.Foundations.QuotientCharts

universe u

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) A

private theorem cellPivot_minor (w : Equiv.Perm (Fin n)) (U : Mat)
    (hU : IsLowerUnitriangular U) (r c : Fin n) (hc : w c < w r) :
    ∃ I J : Fin (FinPermutation.bruhatRank w c (w r) + 1) → Fin n,
      (∀ i, w r ≤ I i) ∧ (∀ j, J j ≤ c) ∧
        ((permBlock w * U).submatrix I J).det = U r c := by
  let S := Finset.univ.filter fun i : Fin n => i ≤ c ∧ w r ≤ w i
  let t := FinPermutation.bruhatRank w c (w r)
  let C : Fin t ↪o Fin n := S.orderEmbOfFin rfl
  have hS (i : Fin t) : C i ≤ c ∧ w r ≤ w (C i) :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  have hC (i : Fin t) : C i < c := by
    refine lt_of_le_of_ne (hS i).1 ?_
    intro e
    exact (not_le_of_gt hc) (e ▸ (hS i).2)
  let I : Fin (t + 1) → Fin n := Fin.snoc (fun i => w (C i)) (w r)
  let J : Fin (t + 1) → Fin n := Fin.snoc C c
  refine ⟨I, J, fun i => ?_, fun j => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · have he : I (Fin.last t) = w r :=
        Fin.snoc_last (α := fun _ : Fin (t + 1) => Fin n) (w r) (fun i => w (C i))
      change w r ≤ I (Fin.last t)
      exact le_of_eq he.symm
    · simpa only [I, Fin.snoc_castSucc] using (hS i).2
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · have he : J (Fin.last t) = c :=
        Fin.snoc_last (α := fun _ : Fin (t + 1) => Fin n) c (fun j => C j)
      change J (Fin.last t) ≤ c
      exact le_of_eq he
    · simpa only [J, Fin.snoc_castSucc] using (hS j).1
  let M := (permBlock w * U).submatrix I J
  have hM : M.IsLowerTriangular := by
    intro i j hij
    have h : i < j := OrderDual.toDual_lt_toDual.mp hij
    clear hij
    revert h
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun h => (not_lt_of_ge (Fin.le_last j) h).elim
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simp only [M, Matrix.submatrix_apply, I, J, Fin.snoc_castSucc, Fin.snoc_last,
          permBlock_mul_apply, Equiv.symm_apply_apply]
        exact hU.1 (OrderDual.toDual_lt_toDual.mpr (hC i))
      · intro h
        simp only [M, Matrix.submatrix_apply, I, J, Fin.snoc_castSucc,
          permBlock_mul_apply, Equiv.symm_apply_apply]
        exact hU.1
          (OrderDual.toDual_lt_toDual.mpr (C.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)))
  change M.det = U r c
  rw [Matrix.det_of_isLowerTriangular _ hM, Fin.prod_univ_castSucc]
  simp only [M, Matrix.submatrix_apply, I, J, Fin.snoc_castSucc,
    Fin.snoc_last, permBlock_mul_apply, Equiv.symm_apply_apply, hU.2,
      Finset.prod_const_one, one_mul]

/-- For a lower unitriangular pivot representative, the southwest rank minors
of the closure kill exactly the entries outside the open cell's inversion positions. -/
theorem lower_eq_cellLower_of_southwest_minors (w : Equiv.Perm (Fin n)) (U : Mat)
    (hU : IsLowerUnitriangular U)
    (h : ∀ (p q : Fin n) (I J : Fin (FinPermutation.bruhatRank w p q + 1) → Fin n),
      (∀ i, q ≤ I i) → (∀ j, J j ≤ p) → ((permBlock w * U).submatrix I J).det = 0) :
    U = cellLower w (fun e => U e.val.2 e.val.1) := by
  ext r c
  rcases lt_trichotomy r c with hlt | rfl | hgt
  · rw [hU.1 (OrderDual.toDual_lt_toDual.mpr hlt),
      (cellLower_isLowerUnitriangular w _).1 (OrderDual.toDual_lt_toDual.mpr hlt)]
  · rw [hU.2, cellLower_diag]
  · by_cases hi : (c, r) ∈ FinPermutation.inversionSet w
    · exact (cellLower_coordinate w (fun e : CellIndex w => U e.val.2 e.val.1) ⟨(c, r), hi⟩).symm
    have hcr : w c < w r := by
      rcases lt_or_gt_of_ne (w.injective.ne hgt.ne) with h' | h'
      · exact h'
      · exact (hi ((FinPermutation.mem_inversionSet_iff w c r).mpr ⟨hgt, h'⟩)).elim
    obtain ⟨I, J, hI, hJ, hminor⟩ := cellPivot_minor w U hU r c hcr
    rw [cellLower, ite_eq_right hgt.ne', dite_eq_right hi, ← hminor]
    exact h c (w r) I J hI hJ

/-- A ring-valued point of a Schubert orbit closure lying in its own pivot chart
has the affine Schubert cell coordinates, including over the dual numbers. -/
theorem schubert_factor_in_pivot_chart (w : Equiv.Perm (Fin n)) (P : CoordinateFlag A n)
    (hP : InBigCell w P) (a : Spec (CommRingCat.of A) ⟶ (schubertVariety K n w).subscheme)
    (ha : a ≫ (schubertVariety K n w).subschemeι = FlagScheme.ofRingFlag K P) :
    ∃! x : CellIndex w → A, cellFlag w x = P := by
  obtain ⟨U, hU, hmatrix⟩ := bigCellMatrix_eq_perm_mul hP
  have hdet : IsUnit (permBlock w * U).det := hmatrix ▸ isUnit_det_bigCellMatrix hP
  have hP' : matrixFlag (permBlock w * U) hdet = P :=
    (matrixFlag_congr' hmatrix.symm).trans (matrixFlag_bigCellMatrix hP)
  have hminor (p q : Fin n) (I J : Fin (FinPermutation.bruhatRank w p q + 1) → Fin n)
      (hI : ∀ i, q ≤ I i) (hJ : ∀ j, J j ≤ p) :
      ((permBlock w * U).submatrix I J).det = 0 := by
    rw [← coordinateMinor_eval (R := K) (permBlock w * U) hdet]
    exact conormal_glPoint_eval_eq_zero_of_factor (schubertVariety K n w) _ hdet a
      (by simpa only [hP'] using ha) (schubertPreimageIdeal.coordinateMinor_mem K w hI hJ)
  let x (e : CellIndex w) := U e.val.2 e.val.1
  have hUx : U = cellLower w x := lower_eq_cellLower_of_southwest_minors w U hU hminor
  have hx : cellFlag w x = P := by
    have hm : cellMatrix w x = permBlock w * U := by
      change permBlock w * cellLower w x = permBlock w * U
      rw [← hUx]
    exact (matrixFlag_congr' hm).trans hP'
  exact ⟨x, hx, fun y hy => cellFlag_injective w (hy.trans hx.symm)⟩

end Counting
