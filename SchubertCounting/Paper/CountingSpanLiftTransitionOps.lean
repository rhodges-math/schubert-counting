module

public import SchubertCounting.Paper.CountingSpanLiftTransition

/-! # Removing unitriangular right factors from the transition equations -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}
variable {A B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}

/-- Inversion preserves upper unitriangularity. -/
theorem isUpperUni_unit_inv {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hB : IsUpperUni B.val) : IsUpperUni (B⁻¹).val := by
  have hB' := hB.inUpperBorel.unit_inv_mem
  refine ⟨hB'.1, fun i => ?_⟩
  have he := congrArg (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) K => A i i) B.val_inv
  change (B.val * B.inv) i i = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i i at he
  rw [IsUpper.mul_apply_self hB.1 hB'.1, hB.2, one_mul, Matrix.one_apply_eq] at he
  exact he

/-- Unitriangular right factors on both flags leave the transition diagonal unchanged. -/
theorem rowDiagValuesIn_sandwich_upper_iff
    {N M : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hN : IsUpperUni N.val) (hM : IsUpperUni M.val) (hB : InUpperBorel B.val) :
    RowDiagValuesIn ν ψ S (N * B * M⁻¹).val ↔ RowDiagValuesIn ν ψ S B.val := by
  have hM' := isUpperUni_unit_inv hM
  have he (i : Fin (m + 1)) : (N * B * M⁻¹).val i i = B.val i i := by
    rw [Units.val_mul, Units.val_mul, IsUpper.mul_apply_self (hN.1.mul hB.1) hM'.1,
      IsUpper.mul_apply_self hN.1 hB.1, hN.2, hM'.2, one_mul, mul_one]
  simp only [RowDiagValuesIn, he]

/-- Restoring upper unitriangular right factors in a transition costs no translation. -/
theorem rowUpperLift_sandwich_mul
    {N M : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hN : IsUpperUni N.val) (hM : IsUpperUni M.val) (hB : InUpperBorel B.val) :
    rowUpperLift ν ψ (N * B * M⁻¹) * rowUpperLift ν ψ M =
      rowUpperLift ν ψ N * rowUpperLift ν ψ B := by
  have hC : InUpperBorel (N * B * M⁻¹).val :=
    (hN.inUpperBorel.mul hB).mul (isUpperUni_unit_inv hM).inUpperBorel
  rw [rowUpperLift_mul_unitri_right ν ψ hC hM, mul_assoc (N * B), inv_mul_cancel, mul_one,
    rowUpperLift_mul_unitri_left ν ψ hN hB]

/-- The identity in every triangular order gives the identity lift. -/
theorem rowTriangularLift_oneMatrix (σ : Equiv.Perm (Fin (m + 1))) :
    rowTriangularLift ν ψ σ (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) = 1 := by
  simp [rowTriangularLift, rowOrderFactor, rowUpperLift_one]

/-- Every triangular lift commutes with translations. -/
theorem rowTriangularLift_commute_translation (σ : Equiv.Perm (Fin (m + 1)))
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (t : V ⊗[ℚ] V) :
    Commute (rowTriangularLift ν ψ σ B) (rowTensorTranslation t) := by
  unfold rowTriangularLift
  exact ((rowPermutationLift_commute_translation ν ψ σ t).mul_left
    (rowUpperLift_commute_translation ν ψ (rowOrderFactor σ B) t)).mul_left
      (rowPermutationLift_commute_translation ν ψ σ t).inv_left

/-- Diagonal values of the left factor are recovered from the product and the right factor. -/
theorem rowDiagValuesIn_left_of_mul_upper (hA : InUpperBorel A.val) (hB : InUpperBorel B.val)
    (hBs : RowDiagValuesIn ν ψ S B.val) (hABs : RowDiagValuesIn ν ψ S (A * B).val) :
    RowDiagValuesIn ν ψ S A.val := by
  intro i
  have h := S.sub_mem (hABs i) (hBs i)
  rw [chart_diagonal_value_mul ν ψ hA hB] at h
  simpa only [add_sub_cancel_right] using h

/-- The third flag transition places the left target diagonal in the common value space. -/
theorem chartTransition_left_diagonal (σ γ : Equiv.Perm (Fin (m + 1)))
    {A X Y B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hA : InUpperBorel (rowOrderFactor σ A).val)
    (hX : InUpperBorel (rowOrderFactor σ X).val)
    (hY : InUpperBorel (rowOrderFactor σ Y).val)
    (hXs : RowDiagValuesIn ν ψ S X.val) (hYs : RowDiagValuesIn ν ψ S Y.val)
    (hBs : RowDiagValuesIn ν ψ S B.val)
    (he : A * X * permMatrixUnit K (m + 1) γ = Y * permMatrixUnit K (m + 1) γ * B) :
    RowDiagValuesIn ν ψ S A.val := by
  let P := permMatrixUnit K (m + 1) γ
  let C := P * B * P⁻¹
  obtain ⟨hC, hE⟩ := chartTransition_factor σ γ hA hX hY he
  have hCs : RowDiagValuesIn ν ψ S C.val := (rowDiagValuesIn_conj_perm_iff γ).mpr hBs
  apply (rowDiagValuesIn_orderFactor_iff σ).mp
  apply rowDiagValuesIn_left_of_mul_upper hA hX ((rowDiagValuesIn_orderFactor_iff σ).mpr hXs)
  rw [← rowOrderFactor_mul, hE, rowOrderFactor_mul]
  exact rowDiagValuesIn_mul_upper hY hC
    ((rowDiagValuesIn_orderFactor_iff σ).mpr hYs) ((rowDiagValuesIn_orderFactor_iff σ).mpr hCs)

end Counting
