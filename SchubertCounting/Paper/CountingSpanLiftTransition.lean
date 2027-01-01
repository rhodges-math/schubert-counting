module

public import SchubertCounting.Paper.CountingSpanLiftModulo

/-! # Lifting a flag transition between two triangular forms -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}

/-- Diagonal values of a conjugated triangular factor are the original values in a new order. -/
theorem rowDiagValuesIn_conj_perm_iff
    (σ : Equiv.Perm (Fin (m + 1))) {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} :
    let P := permMatrixUnit K (m + 1) σ
    RowDiagValuesIn ν ψ S (P * B * P⁻¹).val ↔ RowDiagValuesIn ν ψ S B.val := by
  intro P
  have he : rowOrderFactor σ (P * B * P⁻¹) = B := by simp [P, rowOrderFactor, mul_assoc]
  rw [← rowDiagValuesIn_orderFactor_iff σ (A := P * B * P⁻¹), he]

/-- The triangular conjugate in a flag transition is forced by the matrix equality. -/
theorem chartTransition_factor (σ γ : Equiv.Perm (Fin (m + 1)))
    {A X Y B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hA : InUpperBorel (rowOrderFactor σ A).val)
    (hX : InUpperBorel (rowOrderFactor σ X).val)
    (hY : InUpperBorel (rowOrderFactor σ Y).val)
    (he : A * X * permMatrixUnit K (m + 1) γ = Y * permMatrixUnit K (m + 1) γ * B) :
    let P := permMatrixUnit K (m + 1) γ
    let C := P * B * P⁻¹
    InUpperBorel (rowOrderFactor σ C).val ∧ A * X = Y * C := by
  intro P C
  have hE : A * X = Y * C := by
    apply mul_right_cancel (b := P)
    change A * X * P = Y * (P * B * P⁻¹) * P
    change A * X * P = Y * P * B at he
    rw [he]
    simp [mul_assoc]
  have hC : C = Y⁻¹ * (A * X) := by rw [hE, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨?_, hE⟩
  rw [hC, rowOrderFactor_mul, rowOrderFactor_mul, rowOrderFactor_inv]
  exact hY.unit_inv_mem.mul (hA.mul hX)

/-- The transition diagonal lies in the common value space when the three triangular
factors have their diagonal values there. -/
theorem chartTransition_diagonal (σ γ : Equiv.Perm (Fin (m + 1)))
    {A X Y B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hA : InUpperBorel (rowOrderFactor σ A).val)
    (hX : InUpperBorel (rowOrderFactor σ X).val)
    (hY : InUpperBorel (rowOrderFactor σ Y).val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hXs : RowDiagValuesIn ν ψ S X.val)
    (hYs : RowDiagValuesIn ν ψ S Y.val)
    (he : A * X * permMatrixUnit K (m + 1) γ = Y * permMatrixUnit K (m + 1) γ * B) :
    RowDiagValuesIn ν ψ S B.val := by
  let P := permMatrixUnit K (m + 1) γ
  let C := P * B * P⁻¹
  obtain ⟨hC, hE⟩ := chartTransition_factor σ γ hA hX hY he
  have hS := rowDiagValuesIn_orderFactor_iff (ν := ν) (ψ := ψ) (S := S) σ (A := C)
  apply (rowDiagValuesIn_conj_perm_iff γ (B := B)).mp
  apply hS.mp
  apply rowDiagValuesIn_right_of_mul_upper hY hC ((rowDiagValuesIn_orderFactor_iff σ).mpr hYs)
  rw [← rowOrderFactor_mul, ← hE, rowOrderFactor_mul]
  exact rowDiagValuesIn_mul_upper hA hX
    ((rowDiagValuesIn_orderFactor_iff σ).mpr hAs) ((rowDiagValuesIn_orderFactor_iff σ).mpr hXs)

/-- Within the same triangular order the transition relation lifts modulo the tensor span. -/
theorem chartTransition_mod (σ γ : Equiv.Perm (Fin (m + 1)))
    {A X Y B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hA : InUpperBorel (rowOrderFactor σ A).val)
    (hX : InUpperBorel (rowOrderFactor σ X).val)
    (hY : InUpperBorel (rowOrderFactor σ Y).val) (hB : InUpperBorel B.val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hXs : RowDiagValuesIn ν ψ S X.val)
    (hYs : RowDiagValuesIn ν ψ S Y.val) (hBs : RowDiagValuesIn ν ψ S B.val)
    (he : A * X * permMatrixUnit K (m + 1) γ = Y * permMatrixUnit K (m + 1) γ * B) :
    RowLiftEqModulo S
      (rowTriangularLift ν ψ σ A * rowTriangularLift ν ψ σ X * rowPermutationLift ν ψ m γ)
      (rowTriangularLift ν ψ σ Y * rowPermutationLift ν ψ m γ * rowUpperLift ν ψ B) := by
  let P := permMatrixUnit K (m + 1) γ
  let C := P * B * P⁻¹
  obtain ⟨hC, hE⟩ := chartTransition_factor σ γ hA hX hY he
  have hCs : RowDiagValuesIn ν ψ S C.val := (rowDiagValuesIn_conj_perm_iff γ).mpr hBs
  have hB' : InUpperBorel (rowOrderFactor 1 B).val := by simpa [rowOrderFactor] using hB
  have hJ := rowPermutationLift_mul_triangular ν ψ γ 1 σ (B := B) (C := C) rfl hB' hC
  rw [rowTriangularLift_one] at hJ
  have hAX := rowTriangularLift_mul_mod σ hA hX hAs hXs
  have hYC := rowTriangularLift_mul_mod σ hY hC hYs hCs
  have hP := (hAX.trans ((RowLiftEqModulo.of_eq
    (congrArg (rowTriangularLift ν ψ σ) hE)).trans hYC.symm)).mul_right
      (rowPermutationLift ν ψ m γ)
  refine hP.trans (RowLiftEqModulo.of_eq ?_)
  rw [mul_assoc, ← hJ, ← mul_assoc]

end Counting
