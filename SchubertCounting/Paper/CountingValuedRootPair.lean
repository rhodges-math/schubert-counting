module

public import SchubertCounting.Paper.CountingSpanSwapPivotSum
public import SchubertCounting.Paper.CountingSpanRowSwap
public import SchubertCounting.Paper.CountingValuedChartRoot
public import SchubertCounting.Paper.CountingGenericDeodharCover

/-! # The three leading row values in the unit root calculation -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The swap correction in terms of the two independent first-row values and their pivot sum. -/
theorem rowSwapDelta_eq_sum (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    rowSwapDelta ν ψ A i =
      (ψ (rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterLeft i))) -
        ψ (rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterRight i)))) ⊗ₜ[ℚ]
      (ψ (rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterLeft i))) +
        ψ (rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterRight i))) -
        ψ (bottomPivotValue ν A (letterLeft i) + bottomPivotValue ν A (letterRight i))) := by
  simp only [rowSwapDelta, rowSwapTensor, rowPairDefect, bottomPivotValue,
    laterRowSpan_letterLeft, map_add, map_sub, TensorProduct.sub_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub]
  abel

/-- The unit upper shear adds the lower row to the upper row. -/
theorem row_simpleUpper_one_left (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    ((simpleUpperUnit i (1 : K)).val * A).row (letterLeft i) =
      A.row (letterLeft i) + A.row (letterRight i) := by
  funext j
  change (shear (letterLeft i) (letterRight i) (1 : K) * A) (letterLeft i) j =
    A (letterLeft i) j + A (letterRight i) j
  simp [shear_mul_apply]

/-- The unit upper shear preserves the lower row. -/
theorem row_simpleUpper_one_right (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    ((simpleUpperUnit i (1 : K)).val * A).row (letterRight i) = A.row (letterRight i) := by
  funext j
  change (shear (letterLeft i) (letterRight i) (1 : K) * A) (letterRight i) j =
    A (letterRight i) j
  simp [shear_mul_apply, (letterLeft_ne_letterRight i).symm]

/-- The upper row after a unit shear has the value of the sum of the two cleared rows. -/
theorem pairRowValue_simpleUpper_left (ν : AddValuation K (WithTop Γ))
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    rowPivotValue ν (laterRowSpan ((simpleUpperUnit i (1 : K)).val * A) (letterRight i))
        (((simpleUpperUnit i (1 : K)).val * A).row (letterLeft i)) =
      leadingRowValue ν (clearRow (laterRowSpan A (letterRight i)) (A.row (letterLeft i)) +
        clearRow (laterRowSpan A (letterRight i)) (A.row (letterRight i))) := by
  rw [laterRowSpan_mul_upper (simpleUpperUnit_upperUni i (1 : K)).inUpperBorel,
    row_simpleUpper_one_left, rowPivotValue]
  exact congrArg (leadingRowValue ν) ((clearRowLinear (laterRowSpan A (letterRight i))).map_add _ _)

/-- The lower row's value is unchanged by the upper unit shear. -/
theorem pairRowValue_simpleUpper_right (ν : AddValuation K (WithTop Γ))
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    rowPivotValue ν (laterRowSpan ((simpleUpperUnit i (1 : K)).val * A) (letterRight i))
        (((simpleUpperUnit i (1 : K)).val * A).row (letterRight i)) =
      rowPivotValue ν (laterRowSpan A (letterRight i)) (A.row (letterRight i)) := by
  rw [laterRowSpan_mul_upper (simpleUpperUnit_upperUni i (1 : K)).inUpperBorel,
    row_simpleUpper_one_right]

end Counting
