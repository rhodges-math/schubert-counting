module

public import SchubertCounting.Paper.CountingSpanTriOrders

/-! # The lift in any triangular order -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
variable {m : ℕ}

/-- A factor read in the triangular order specified by a permutation. -/
def rowOrderFactor (σ : Equiv.Perm (Fin (m + 1))) (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  (permMatrixUnit K (m + 1) σ)⁻¹ * B * permMatrixUnit K (m + 1) σ

/-- The lift of a matrix that is triangular in a specified order. -/
noncomputable def rowTriangularLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ : Equiv.Perm (Fin (m + 1))) (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
  rowPermutationLift ν ψ m σ * rowUpperLift ν ψ (rowOrderFactor σ B) *
    (rowPermutationLift ν ψ m σ)⁻¹

/-- The lift for the increasing order is the upper triangular lift. -/
theorem rowTriangularLift_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    rowTriangularLift ν ψ 1 B = rowUpperLift ν ψ B := by
  simp [rowTriangularLift, rowOrderFactor]

/-- The decreasing row order gives the lower triangular lift. -/
noncomputable def rowLowerLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
  rowTriangularLift ν ψ Fin.revPerm B

/-- Multiplication of the factors commutes with reading a triangular order. -/
theorem rowOrderFactor_mul (σ : Equiv.Perm (Fin (m + 1)))
    (B C : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    rowOrderFactor σ (B * C) = rowOrderFactor σ B * rowOrderFactor σ C := by
  simp [rowOrderFactor, mul_assoc]

/-- The lifts defined in two triangular orders agree on the intersection. -/
theorem rowTriangularLift_eq (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ τ : Equiv.Perm (Fin (m + 1))) (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)
    (hσ : InUpperBorel (rowOrderFactor σ B).val) (hτ : InUpperBorel (rowOrderFactor τ B).val) :
    rowTriangularLift ν ψ σ B = rowTriangularLift ν ψ τ B := by
  let η := τ⁻¹ * σ
  have hη : τ * η = σ := by simp [η]
  have hC : permMatrixUnit K (m + 1) η * rowOrderFactor σ B *
      (permMatrixUnit K (m + 1) η)⁻¹ = rowOrderFactor τ B := by
    simp [η, rowOrderFactor, _root_.mul_inv_rev, mul_assoc]
  have hcompat := rowPermutationLift_mul_upper ν ψ η hσ (hC.symm ▸ hτ)
  rw [hC] at hcompat
  have hL : rowPermutationLift ν ψ m σ =
      rowPermutationLift ν ψ m τ * rowPermutationLift ν ψ m η := by
    rw [← map_mul, hη]
  let P := rowPermutationLift ν ψ m τ
  let Q := rowPermutationLift ν ψ m η
  let U := rowUpperLift ν ψ (rowOrderFactor σ B)
  let W := rowUpperLift ν ψ (rowOrderFactor τ B)
  change Q * U = W * Q at hcompat
  unfold rowTriangularLift
  rw [hL]
  change P * Q * U * (P * Q)⁻¹ = P * W * P⁻¹
  calc
    _ = P * (Q * U) * Q⁻¹ * P⁻¹ := by simp only [_root_.mul_inv_rev, mul_assoc]
    _ = _ := by rw [hcompat]; simp [mul_assoc]

/-- The diagonal product correction holds in every triangular order. -/
theorem rowTriangularLift_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ : Equiv.Perm (Fin (m + 1))) (B C : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)
    (hB : InUpperBorel (rowOrderFactor σ B).val) (hC : InUpperBorel (rowOrderFactor σ C).val) :
    rowTriangularLift ν ψ σ B * rowTriangularLift ν ψ σ C =
      rowTensorTranslation (rowDiagTensor ν ψ (rowOrderFactor σ B).val (rowOrderFactor σ C).val) *
        rowTriangularLift ν ψ σ (B * C) := by
  let P := rowPermutationLift ν ψ m σ
  let U := rowUpperLift ν ψ (rowOrderFactor σ B)
  let W := rowUpperLift ν ψ (rowOrderFactor σ C)
  let T : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
    rowTensorTranslation (rowDiagTensor ν ψ (rowOrderFactor σ B).val (rowOrderFactor σ C).val)
  let Z := rowUpperLift ν ψ (rowOrderFactor σ (B * C))
  have he : U * W = T * Z := by
    change rowUpperLift ν ψ (rowOrderFactor σ B) * rowUpperLift ν ψ (rowOrderFactor σ C) = _
    rw [rowUpperLift_mul ν ψ hB hC, ← rowOrderFactor_mul]
  have hc : P * T = T * P := (rowPermutationLift_commute_translation ν ψ σ _).eq
  change (P * U * P⁻¹) * (P * W * P⁻¹) = T * (P * Z * P⁻¹)
  calc
    _ = P * (U * W) * P⁻¹ := by simp [mul_assoc]
    _ = (P * T) * Z * P⁻¹ := by rw [he]; simp only [mul_assoc]
    _ = _ := by rw [hc]; simp only [mul_assoc]

end Counting
