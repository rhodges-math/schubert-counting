module

public import SchubertCounting.Paper.CountingSpanSwapAction

/-! # Upper triangular lifts and their product correction -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

/-- Left multiplication on the first coordinate with a translation depending on that coordinate. -/
def skewTensorPerm {G T : Type*} [Group G] [AddGroup T] (B : G) (d : G → T) :
    Equiv.Perm (G × T) where
  toFun p := (B * p.1, p.2 + d p.1)
  invFun p := (B⁻¹ * p.1, p.2 - d (B⁻¹ * p.1))
  left_inv p := by simp [← mul_assoc]
  right_inv p := by simp [← mul_assoc]

/-- A fixed translation in the tensor coordinate. -/
def rowTensorTranslation {G T : Type*} [Group G] [AddGroup T] (t : T) : Equiv.Perm (G × T) :=
  skewTensorPerm 1 fun _ => t

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The pairing of the diagonal values of two triangular factors. -/
noncomputable def rowDiagTensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B C : Matrix (Fin n) (Fin n) K) : V ⊗[ℚ] V :=
  ∑ i, ψ (val0 ν (B i i)) ⊗ₜ[ℚ] ψ (val0 ν (C i i))

/-- The pairing of an upper triangular diagonal with the bottom-up pivots of a matrix. -/
noncomputable def rowUpperDelta (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B A : Matrix (Fin n) (Fin n) K) : V ⊗[ℚ] V :=
  ∑ i, ψ (val0 ν (B i i)) ⊗ₜ[ℚ] ψ (bottomPivotValue ν A i)

/-- The upper triangular lift with the prescribed diagonal correction. -/
noncomputable def rowUpperLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B : (Matrix (Fin n) (Fin n) K)ˣ) :
    Equiv.Perm ((Matrix (Fin n) (Fin n) K)ˣ × (V ⊗[ℚ] V)) :=
  skewTensorPerm B fun A => rowUpperDelta ν ψ B.val A.val

/-- The change of an upper correction under a second upper triangular multiplication. -/
theorem rowUpperDelta_right_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (B : Matrix (Fin n) (Fin n) K) {A C : Matrix (Fin n) (Fin n) K}
    (hA : IsUnit A) (hC : InUpperBorel C) :
    rowUpperDelta ν ψ B (C * A) = rowUpperDelta ν ψ B A + rowDiagTensor ν ψ B C := by
  simp only [rowUpperDelta, rowDiagTensor, bottomPivotValue_mul_upper ν hA hC, map_add,
    TensorProduct.tmul_add, Finset.sum_add_distrib]

/-- Upper triangular factors add their diagonal contributions. -/
theorem rowUpperDelta_left_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B C : Matrix (Fin n) (Fin n) K} (hB : InUpperBorel B) (hC : InUpperBorel C)
    (A : Matrix (Fin n) (Fin n) K) :
    rowUpperDelta ν ψ (B * C) A = rowUpperDelta ν ψ B A + rowUpperDelta ν ψ C A := by
  unfold rowUpperDelta
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsUpper.mul_apply_self hB.1 hC.1, val0_mul ν (hB.2 i).ne_zero (hC.2 i).ne_zero,
    map_add, TensorProduct.add_tmul]

/-- The product of upper triangular lifts differs from the lift of the product by a translation. -/
theorem rowUpperLift_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B C : (Matrix (Fin n) (Fin n) K)ˣ} (hB : InUpperBorel B.val) (hC : InUpperBorel C.val) :
    rowUpperLift ν ψ B * rowUpperLift ν ψ C =
      rowTensorTranslation (rowDiagTensor ν ψ B.val C.val) * rowUpperLift ν ψ (B * C) := by
  ext p : 1
  obtain ⟨A, t⟩ := p
  apply Prod.ext
  · change B * (C * A) = 1 * ((B * C) * A)
    rw [one_mul, mul_assoc]
  · change t + rowUpperDelta ν ψ C.val A.val + rowUpperDelta ν ψ B.val (C.val * A.val) =
      t + rowUpperDelta ν ψ (B.val * C.val) A.val + rowDiagTensor ν ψ B.val C.val
    rw [rowUpperDelta_right_mul ν ψ B.val A.isUnit hC, rowUpperDelta_left_mul ν ψ hB hC]
    abel

end Counting
