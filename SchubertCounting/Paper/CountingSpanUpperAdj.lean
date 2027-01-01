module

public import SchubertCounting.Paper.CountingSpanUpperAction

/-! # Compatibility of adjacent swap lifts with upper unipotent lifts -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- An upper unitriangular row change contributes no tensor translation. -/
theorem rowUpperDelta_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B : Matrix (Fin n) (Fin n) K} (hB : IsUpperUni B) (A : Matrix (Fin n) (Fin n) K) :
    rowUpperDelta ν ψ B A = 0 := by
  simp [rowUpperDelta, hB.2]

/-- All upper triangular lifts commute with fixed tensor translations. -/
theorem rowUpperLift_commute_translation (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B : (Matrix (Fin n) (Fin n) K)ˣ) (t : V ⊗[ℚ] V) :
    Commute (rowUpperLift ν ψ B) (rowTensorTranslation t) := by
  show rowUpperLift ν ψ B * rowTensorTranslation t = rowTensorTranslation t * rowUpperLift ν ψ B
  ext p : 1
  obtain ⟨A, x⟩ := p
  change (B * (1 * A), x + t + rowUpperDelta ν ψ B.val (1 * A).val) =
    (1 * (B * A), x + rowUpperDelta ν ψ B.val A.val + t)
  simp only [one_mul]
  congr 1
  abel

/-- Swapping rows commutes with lifting a unipotent factor whose conjugate stays upper. -/
theorem rowSwapPerm_mul_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin (n - 1)) {B C : (Matrix (Fin n) (Fin n) K)ˣ}
    (hB : IsUpperUni B.val) (hC : IsUpperUni C.val)
    (hBC : permMatrixUnit K n (adjSwap i) * B = C * permMatrixUnit K n (adjSwap i)) :
    rowSwapPerm ν ψ i * rowUpperLift ν ψ B = rowUpperLift ν ψ C * rowSwapPerm ν ψ i := by
  ext p : 1
  obtain ⟨A, t⟩ := p
  apply Prod.ext
  · change permMatrixUnit K n (adjSwap i) * (B * A) =
        C * (permMatrixUnit K n (adjSwap i) * A)
    rw [← mul_assoc, hBC, mul_assoc]
  · have he : permBlock (adjSwap i) * (B.val * A.val) =
        C.val * (permBlock (adjSwap i) * A.val) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact congrArg (· * A.val) (congrArg Units.val hBC)
    have hPA : IsUnit (permBlock (adjSwap i) * A.val) :=
      (permMatrixUnit K n (adjSwap i) * A).isUnit
    have hd : rowSwapDelta ν ψ (B.val * A.val) i = rowSwapDelta ν ψ A.val i := by
      simp only [rowSwapDelta_eq, he, bottomPivotValue_mul_upper ν hPA hC.inUpperBorel,
        bottomPivotValue_mul_upper ν A.isUnit hB.inUpperBorel, hB.2, hC.2, val0_one, add_zero]
    change t + rowUpperDelta ν ψ B.val A.val + rowSwapDelta ν ψ (B.val * A.val) i =
      t + rowSwapDelta ν ψ A.val i + rowUpperDelta ν ψ C.val (permBlock (adjSwap i) * A.val)
    rw [rowUpperDelta_upperUni ν ψ hB, rowUpperDelta_upperUni ν ψ hC, hd, add_zero, add_zero]

end Counting
