module

public import SchubertCounting.Paper.CountingTriangleLatticeGaussianCovariance
public import Mathlib.Data.List.FinRange

/-! # Independence of the pivot sum from the row order over division rings -/

@[expose] public section

namespace Counting

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

private theorem gaussianRowSpan_next {n : ℕ} (A : Matrix (Fin n) (Fin n) D) (i : Fin n) :
    gaussianRowSpan A (i.val + 1) = gaussianRowSpan A i.val ⊔ Submodule.span D {A.row i} := by
  have h : {j : Fin n | j.val < i.val + 1} = {j | j.val < i.val} ∪ {i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
      · exact .inl hj
      · exact .inr (Fin.ext hj)
    · rintro (hj | rfl)
      · exact hj.trans (Nat.lt_succ_self _)
      · exact Nat.lt_succ_self _
  simp only [gaussianRowSpan, h, Set.image_union, Set.image_singleton, Submodule.span_union]

private theorem gaussianRowSpan_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) D) :
    gaussianRowSpan A 0 = ⊥ := by
  simp [gaussianRowSpan]

/-- The row-list pivot sum agrees with the sum of the Gaussian pivot values. -/
theorem gaussianRowList_pivotSum (ν : AddValuation D (WithTop Γ)) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) (hA : IsUnit A) :
    IndependentRows ⊥ (List.ofFn A.row) ∧
      rowPivotSum ν ⊥ (List.ofFn A.row) =
        ∑ i : Fin n, leadingRowValue ν (gaussianClearRow A i.val i) := by
  let v (i : Fin n) := leadingRowValue ν (gaussianClearRow A i.val i)
  let rows := List.ofFn A.row
  let vals := List.ofFn v
  have hrows : rows.length = n := List.length_ofFn
  have hvals : vals.length = n := List.length_ofFn
  have aux (k : ℕ) (hk : k ≤ n) :
      IndependentRows (gaussianRowSpan A k) (rows.drop k) ∧
      rowPivotSum ν (gaussianRowSpan A k) (rows.drop k) = (vals.drop k).sum := by
    refine Nat.decreasingInduction (motive := fun k _ =>
      IndependentRows (gaussianRowSpan A k) (rows.drop k) ∧
      rowPivotSum ν (gaussianRowSpan A k) (rows.drop k) = (vals.drop k).sum) ?_ ?_ hk
    · intro k hk ih
      let i : Fin n := ⟨k, hk⟩
      have hrow : rows.drop k = A.row i :: rows.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa only [hrows] using hk)]
        simp only [rows, List.getElem_ofFn, i]
      have hval : vals.drop k = v i :: vals.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa only [hvals] using hk)]
        simp only [vals, List.getElem_ofFn, i]
      have hspan : gaussianRowSpan A k ⊔ Submodule.span D {A.row i} =
          gaussianRowSpan A (k + 1) := (gaussianRowSpan_next A i).symm
      rw [hrow, hval, IndependentRows, rowPivotSum, hspan, List.sum_cons, ih.2]
      refine ⟨⟨?_, ih.1⟩, rfl⟩
      exact ((Matrix.linearIndependent_rows_of_isUnit hA).linearIndepOn _).notMem_span_of_insert
        (lt_irrefl k)
    · rw [List.drop_of_length_le (by rw [hrows]), List.drop_of_length_le (by rw [hvals])]
      exact ⟨trivial, rfl⟩
  simpa only [gaussianRowSpan_zero, List.drop_zero, List.sum_ofFn, rows, vals, v] using
    aux 0 (Nat.zero_le n)

variable {m : ℕ}

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The finite sum of pivot values for the specified row order. -/
noncomputable def divisionRingPivotSum (ν : AddValuation D (WithTop Γ)) (A : U)
    (π : Equiv.Perm (Fin (m + 1))) : Γ :=
  ∑ i, divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A π i

/-- The ordered pivot sum is the row-list sum in the same row order. -/
theorem divisionRingPivotSum_eq_rowList (ν : AddValuation D (WithTop Γ)) (A : U)
    (π : Equiv.Perm (Fin (m + 1))) :
    divisionRingPivotSum ν A π = rowPivotSum ν ⊥ (List.ofFn (A.val.row ∘ π)) := by
  let B := (permMatrixUnit D (m + 1) π)⁻¹ * A
  have hRow : B.val.row = A.val.row ∘ π := by
    funext i j
    change (((permMatrixUnit D (m + 1) π)⁻¹ * A).val) i j = A.val (π i) j
    rw [← map_inv]
    exact permBlock_mul_apply π⁻¹ A.val i j
  let v (i : Fin (m + 1)) := leadingRowValue ν (gaussianClearRow B.val i.val i)
  have hVal (i : Fin (m + 1)) :
      divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A π i = v (π.symm i) :=
    (leadingRowValue_of_begins ν (gaussianPivotColumn_begins B.val B.isUnit (π.symm i))).symm
  rw [divisionRingPivotSum]
  simp_rw [hVal]
  rw [Equiv.sum_comp π.symm v, ← (gaussianRowList_pivotSum ν B.val B.isUnit).2, hRow]

/-- Any permutation of the row labels leaves the sum of the pivot values unchanged. -/
theorem divisionRingPivotSum_eq_identity (ν : AddValuation D (WithTop Γ)) (A : U)
    (π : Equiv.Perm (Fin (m + 1))) : divisionRingPivotSum ν A π = divisionRingPivotSum ν A 1 := by
  rw [divisionRingPivotSum_eq_rowList, divisionRingPivotSum_eq_rowList ν A 1]
  change rowPivotSum ν ⊥ (List.ofFn (A.val.row ∘ π)) = rowPivotSum ν ⊥ (List.ofFn A.val.row)
  exact (rowPivotSum_perm ν (π.ofFn_comp_perm A.val.row).symm
    (gaussianRowList_pivotSum ν A.val A.isUnit).1).2.symm

end Counting
