module

public import SchubertCounting.Paper.CountingSpanAdjRows

/-! # The two pivot values at an adjacent exchange -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- An adjacent exchange preserves each pivot value outside its pair of rows. -/
theorem bottomPivotValue_adj_of_ne (ν : AddValuation K (WithTop Γ))
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) {j : Fin n}
    (hL : j ≠ letterLeft i) (hR : j ≠ letterRight i) :
    bottomPivotValue ν (permBlock (adjSwap i) * A) j = bottomPivotValue ν A j := by
  rw [bottomPivotValue, laterRowSpan_adjSwap A i hL, row_adjSwap_of_ne A i hL hR]
  rfl

/-- Exchanging adjacent rows leaves the sum of their pivot values unchanged. -/
theorem bottomPivotValue_adj_sum (ν : AddValuation K (WithTop Γ))
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (i : Fin (n - 1)) :
    bottomPivotValue ν (permBlock (adjSwap i) * A) (letterLeft i) +
      bottomPivotValue ν (permBlock (adjSwap i) * A) (letterRight i) =
    bottomPivotValue ν A (letterLeft i) + bottomPivotValue ν A (letterRight i) := by
  have hR := row_not_mem_laterRowSpan hA (letterRight i)
  have hL := row_not_mem_laterRowSpan hA (letterLeft i)
  rw [laterRowSpan_letterLeft] at hL
  have hL' := mt Submodule.mem_sup_left hL
  have hRL := row_not_mem_sup_swap hR hL
  have hcorr := rowPairDefect_comm ν hR hL' hL hRL
  simp only [rowPairDefect] at hcorr
  simp only [bottomPivotValue, laterRowSpan_letterLeft,
    laterRowSpan_adjSwap A i (letterLeft_ne_letterRight i).symm, row_adjSwap_upper,
    row_adjSwap_lower]
  rw [← sub_eq_zero]
  calc _ = (rowPivotValue ν (laterRowSpan A (letterRight i) ⊔ Submodule.span K
        {A.row (letterLeft i)}) (A.row (letterRight i)) -
          rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterRight i))) -
      (rowPivotValue ν (laterRowSpan A (letterRight i) ⊔ Submodule.span K
        {A.row (letterRight i)}) (A.row (letterLeft i)) -
          rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterLeft i))) := by abel
    _ = 0 := sub_eq_zero.mpr hcorr.symm

end Counting
