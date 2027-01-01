module

public import SchubertCounting.Paper.CountingSpanDiagPair

/-! # Compatibility of adjacent swap lifts with diagonal factors -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- An adjacent permutation preserves diagonal matrices and nonzero diagonal entries. -/
theorem isDiagUnit_adjSwap_conj {B : Matrix (Fin n) (Fin n) K} (hB : IsDiagUnit B)
    (i : Fin (n - 1)) : IsDiagUnit (permBlock (adjSwap i) * B * permBlock (adjSwap i)) := by
  refine ⟨fun r c h => ?_, fun k => ?_⟩
  · have hsymm : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
    rw [permBlock_mul_mul_permBlock_apply, hsymm]
    exact hB.1 _ _ fun e => h ((adjSwap i).injective e)
  · rw [diag_adjSwap_conj]
    exact hB.2 _

/-- The extra swap correction after a diagonal scaling is its change in diagonal pairing. -/
theorem rowSwapDelta_mul_diag (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsDiagUnit B) (i : Fin (n - 1)) :
    rowSwapDelta ν ψ (B * A) i = rowSwapDelta ν ψ A i +
      (ψ (val0 ν (B (letterLeft i) (letterLeft i))) -
        ψ (val0 ν (B (letterRight i) (letterRight i)))) ⊗ₜ[ℚ]
      (ψ (bottomPivotValue ν (permBlock (adjSwap i) * A) (letterRight i)) -
        ψ (bottomPivotValue ν A (letterLeft i))) := by
  let Q : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
  have hQ : Q * Q = 1 := permBlock_adjSwap_mul_self i
  have hEq : Q * (B * A) = (Q * B * Q) * (Q * A) := by
    rw [show (Q * B * Q) * (Q * A) = (Q * B) * (Q * Q) * A by simp only [Matrix.mul_assoc],
      hQ, Matrix.mul_one, Matrix.mul_assoc]
  have hPA : IsUnit (Q * A) :=
    (permMatrixUnit K n (adjSwap i)).isUnit.mul hA
  have hC := isDiagUnit_adjSwap_conj hB i
  have hR : adjSwap i (letterRight i) = letterLeft i := Equiv.swap_apply_right _ _
  rw [rowSwapDelta_eq ν ψ (B * A), rowSwapDelta_eq ν ψ A]
  change ψ (bottomPivotValue ν (Q * (B * A)) (letterRight i) -
    bottomPivotValue ν (B * A) (letterRight i)) ⊗ₜ[ℚ]
    ψ (bottomPivotValue ν (Q * (B * A)) (letterRight i) -
      bottomPivotValue ν (B * A) (letterLeft i)) = _
  rw [hEq]
  simp only [bottomPivotValue_mul_upper ν hPA hC.inUpperBorel,
    bottomPivotValue_mul_upper ν hA hB.inUpperBorel, Q, diag_adjSwap_conj, hR,
    add_sub_add_right_eq_sub, map_add, map_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul]
  abel

/-- Diagonal lifts conjugate through adjacent permutation lifts. -/
theorem rowSwapPerm_mul_diag (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin (n - 1)) {B C : (Matrix (Fin n) (Fin n) K)ˣ}
    (hB : IsDiagUnit B.val)
    (hBC : permMatrixUnit K n (adjSwap i) * B = C * permMatrixUnit K n (adjSwap i)) :
    rowSwapPerm ν ψ i * rowUpperLift ν ψ B = rowUpperLift ν ψ C * rowSwapPerm ν ψ i := by
  ext p : 1
  obtain ⟨A, t⟩ := p
  apply Prod.ext
  · change permMatrixUnit K n (adjSwap i) * (B * A) =
        C * (permMatrixUnit K n (adjSwap i) * A)
    rw [← mul_assoc, hBC, mul_assoc]
  · let Q : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
    have hEq : Q * B.val = C.val * Q := congrArg Units.val hBC
    have hC : C.val = Q * B.val * Q := by
      rw [hEq, Matrix.mul_assoc, show Q * Q = 1 from permBlock_adjSwap_mul_self i, Matrix.mul_one]
    change t + rowUpperDelta ν ψ B.val A.val + rowSwapDelta ν ψ (B.val * A.val) i =
      t + rowSwapDelta ν ψ A.val i + rowUpperDelta ν ψ C.val (Q * A.val)
    rw [hC, rowUpperDelta_conj_adjSwap ν ψ A.isUnit B.val i,
      rowSwapDelta_mul_diag ν ψ A.isUnit hB i]
    abel

end Counting
