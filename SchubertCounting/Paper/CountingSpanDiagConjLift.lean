module

public import SchubertCounting.Paper.CountingSpanDiagLiftBasic

/-! # Conjugating triangular lifts by diagonal factors -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- In an upper triangular order, diagonal conjugation of a unitriangular factor is compatible
with the lifts. The two extra diagonal translations cancel. -/
theorem rowUpperLift_diag_conj_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D U : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) (hU : IsUpperUni U.val) :
    rowUpperLift ν ψ D * rowUpperLift ν ψ U * (rowUpperLift ν ψ D)⁻¹ =
      rowUpperLift ν ψ (D * U * D⁻¹) := by
  let x := rowDiagTensor ν ψ D.val D.val
  let A := rowUpperLift ν ψ D
  let B := rowUpperLift ν ψ U
  let C := rowUpperLift ν ψ D⁻¹
  let T : Equiv.Perm ((Matrix (Fin n) (Fin n) K)ˣ × (V ⊗[ℚ] V)) := rowTensorTranslation x
  let R := rowUpperLift ν ψ (D * U * D⁻¹)
  have hpair' : rowDiagTensor ν ψ (D * U).val D.inv = -x := by
    rw [← rowDiagTensor_diag_inv ν ψ hD]
    unfold rowDiagTensor
    refine Finset.sum_congr rfl fun i _ => ?_
    change ψ (val0 ν ((D.val * U.val) i i)) ⊗ₜ[ℚ] ψ (val0 ν (D.inv i i)) = _
    rw [IsUpper.mul_apply_self hD.inUpperBorel.1 hU.1, hU.2, mul_one]
  have hpair : rowDiagTensor ν ψ (D * U).val (D⁻¹).val = -x := hpair'
  have hABC : (A * B) * C = rowTensorTranslation (-x) * R := by
    change (rowUpperLift ν ψ D * rowUpperLift ν ψ U) * rowUpperLift ν ψ D⁻¹ = _
    rw [rowUpperLift_mul_unitri_right ν ψ hD.inUpperBorel hU,
      rowUpperLift_mul ν ψ (hD.inUpperBorel.mul hU.inUpperBorel) (isDiagUnit_inv hD).inUpperBorel,
      hpair]
  have hA : A * T = T * A := (rowUpperLift_commute_translation ν ψ D x).eq
  have hB : B * T = T * B := (rowUpperLift_commute_translation ν ψ U x).eq
  have hInv : A⁻¹ = T * C := rowUpperLift_diag_inv ν ψ hD
  change (A * B) * A⁻¹ = R
  calc
    _ = (A * B) * (T * C) := by rw [hInv]
    _ = A * ((B * T) * C) := by simp only [mul_assoc]
    _ = (A * T) * (B * C) := by rw [hB]; simp only [mul_assoc]
    _ = T * ((A * B) * C) := by rw [hA]; simp only [mul_assoc]
    _ = _ := by
      rw [hABC, ← mul_assoc, rowTensorTranslation_add, add_neg_cancel, rowTensorTranslation_zero,
        one_mul]

/-- Taking the inverse commutes with reading a triangular order. -/
theorem rowOrderFactor_inv {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    rowOrderFactor σ B⁻¹ = (rowOrderFactor σ B)⁻¹ := by
  simp only [rowOrderFactor, _root_.mul_inv_rev, inv_inv, mul_assoc]

/-- Diagonal conjugation of a unitriangular factor respects the lift in any triangular order. -/
theorem rowTriangularLift_diag_conj_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) {D U : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hD : IsDiagUnit D.val) (hU : IsUpperUni (rowOrderFactor σ U).val) :
    rowTriangularLift ν ψ σ (D * U * D⁻¹) =
      rowUpperLift ν ψ D * rowTriangularLift ν ψ σ U * (rowUpperLift ν ψ D)⁻¹ := by
  let P := rowPermutationLift ν ψ m σ
  let E := rowUpperLift ν ψ (rowOrderFactor σ D)
  let F := rowUpperLift ν ψ (rowOrderFactor σ U)
  have hD' := isDiagUnit_rowOrderFactor σ hD
  have hD₁ : InUpperBorel (rowOrderFactor 1 D).val := by
    simpa [rowOrderFactor] using hD.inUpperBorel
  have hLift : rowTriangularLift ν ψ σ D = rowUpperLift ν ψ D :=
    (rowTriangularLift_eq ν ψ σ 1 D hD'.inUpperBorel hD₁).trans (rowTriangularLift_one ν ψ D)
  have he : rowUpperLift ν ψ (rowOrderFactor σ (D * U * D⁻¹)) = E * F * E⁻¹ := by
    rw [rowOrderFactor_mul, rowOrderFactor_mul, rowOrderFactor_inv]
    exact (rowUpperLift_diag_conj_upperUni ν ψ hD' hU).symm
  calc
    _ = P * (E * F * E⁻¹) * P⁻¹ := by unfold rowTriangularLift; rw [he]
    _ = (P * E * P⁻¹) * (P * F * P⁻¹) * (P * E * P⁻¹)⁻¹ := by
      simp [_root_.mul_inv_rev, mul_assoc]
    _ = _ := by
      change rowTriangularLift ν ψ σ D * rowTriangularLift ν ψ σ U *
        (rowTriangularLift ν ψ σ D)⁻¹ = _
      rw [hLift]

end Counting
