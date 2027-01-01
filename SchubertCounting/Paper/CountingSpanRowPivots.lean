module

public import SchubertCounting.Paper.CountingSpanPivotSum
public import SchubertCounting.Paper.CountingThirdFlag
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Pivots when processing a matrix from the bottom upwards

An upper triangular row change preserves each preceding row space. Its effect on the
next leading entry is the multiplication by the diagonal coefficient of that row.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- The span of the rows strictly below the indicated row. -/
def laterRowSpan (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : Submodule K (Fin n → K) :=
  Submodule.span K (A.row '' {j | i < j})

/-- A row below the current row belongs to the preceding space. -/
theorem row_mem_laterRowSpan (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hij : i < j) :
    A.row j ∈ laterRowSpan A i := Submodule.subset_span ⟨j, hij, rfl⟩

/-- The current row of a nonsingular matrix is outside the preceding space. -/
theorem row_not_mem_laterRowSpan {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (i : Fin n) :
    A.row i ∉ laterRowSpan A i := by
  have hlin := Matrix.linearIndependent_rows_of_isUnit hA
  exact (hlin.linearIndepOn _).notMem_span_of_insert (lt_irrefl i)

/-- Upper triangular row operations send each preceding space into the original space. -/
theorem laterRowSpan_mul_le {A B : Matrix (Fin n) (Fin n) K} (hB : IsUpper B) (i : Fin n) :
    laterRowSpan (B * A) i ≤ laterRowSpan A i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  rw [Matrix.row_mul_eq_vecMul_row, Matrix.vecMul_eq_sum]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : i < k
  · exact Submodule.smul_mem _ _ (row_mem_laterRowSpan A hk)
  · have hkj : k < j := (le_of_not_gt hk).trans_lt hj
    change B j k • A.row k ∈ laterRowSpan A i
    rw [hB _ _ hkj, zero_smul]
    exact Submodule.zero_mem _

/-- Invertible upper triangular row operations preserve the preceding space. -/
theorem laterRowSpan_mul_upper {A B : Matrix (Fin n) (Fin n) K} (hB : InUpperBorel B) (i : Fin n) :
    laterRowSpan (B * A) i = laterRowSpan A i := by
  obtain ⟨C, hC, hCB, -⟩ := hB.exists_inv
  have he := laterRowSpan_mul_le (A := B * A) hC.1 i
  rw [← Matrix.mul_assoc, hCB, Matrix.one_mul] at he
  exact le_antisymm (laterRowSpan_mul_le hB.1 i) he

/-- Clearing after an upper row operation keeps only the contribution of the current row. -/
theorem clearRow_mul_upper {A B : Matrix (Fin n) (Fin n) K} (hB : IsUpper B) (i : Fin n) :
    clearRow (laterRowSpan A i) ((B * A).row i) =
      B i i • clearRow (laterRowSpan A i) (A.row i) := by
  let f := clearRowLinear (laterRowSpan A i)
  change f ((B * A).row i) = _
  rw [Matrix.row_mul_eq_vecMul_row, Matrix.vecMul_eq_sum, map_sum, Finset.sum_eq_single i]
  · exact f.map_smul _ _
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · change f (B i j • A.row j) = 0
      rw [hB _ _ hj, zero_smul, map_zero]
    · rw [f.map_smul]
      change B i j • clearRow (laterRowSpan A i) (A.row j) = 0
      rw [clearRow_eq_zero_iff.mpr (row_mem_laterRowSpan A hj), smul_zero]
  · simp

/-- The pivot value recorded at a row when processing from bottom to top. -/
noncomputable def bottomPivotValue (ν : AddValuation K (WithTop Γ))
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : Γ :=
  rowPivotValue ν (laterRowSpan A i) (A.row i)

/-- Under an invertible upper row operation, each pivot gains the value of the diagonal entry. -/
theorem bottomPivotValue_mul_upper (ν : AddValuation K (WithTop Γ))
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : InUpperBorel B) (i : Fin n) :
    bottomPivotValue ν (B * A) i = bottomPivotValue ν A i + val0 ν (B i i) := by
  have hne := mt clearRow_eq_zero_iff.mp (row_not_mem_laterRowSpan hA i)
  unfold bottomPivotValue rowPivotValue
  rw [laterRowSpan_mul_upper hB, clearRow_mul_upper hB.1,
    leadingRowValue_smul ν hne (hB.2 i).ne_zero, add_comm]

end Counting
