module

public import SchubertCounting.Paper.CountingTriangleLatticeLiftBridge
public import SchubertCounting.Paper.CountingTriangleLatticeTarget

/-! # The intrinsic target exchange tensor is the normal-form lift translation -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private theorem rowSwapDelta_perm_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (ρ : Equiv.Perm (Fin (m + 1))) {B : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hB : InUpperBorel B) (i : Fin m) :
    rowSwapDelta (n := m + 1) ν ψ (permBlock ρ * B) i = 0 := by
  let s := adjSwap (n := m + 1) i
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  have he : bottomPivotValue ν (permBlock s * (permBlock ρ * B)) r =
      bottomPivotValue ν (permBlock ρ * B) l := by
    rw [← Matrix.mul_assoc, permBlock_mul, bottomPivotValue_perm_upper ν _ hB,
      bottomPivotValue_perm_upper ν _ hB]
    change val0 ν (B (ρ.symm (s r)) (ρ.symm (s r))) = _
    rw [show s r = l from Equiv.swap_apply_right l r]
  rw [rowSwapDelta_eq, he, sub_self, map_zero, TensorProduct.tmul_zero]

/-- Reordering a permuted upper triangular matrix produces no lift translation. -/
theorem rowPermutationDelta_perm_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ ρ : Equiv.Perm (Fin (m + 1))) {B : U} (hB : InUpperBorel B.val) :
    rowPermutationDelta ν ψ σ (permMatrixUnit K (m + 1) ρ * B) = 0 := by
  let P := permMatrixUnit K (m + 1)
  refine (BruhatIntervals.TypeA.coxeterSystem m).simple_induction_left
    (p := fun w => rowPermutationDelta ν ψ w (P ρ * B) = 0) σ ?_ ?_
  · simp [rowPermutationDelta]
  · intro w i ih
    rw [BruhatIntervals.TypeA.coxeterSystem_simple, rowPermutationDelta_mul, ih, zero_add]
    change rowPermutationDelta ν ψ (adjSwap (n := m + 1) i) (P w * (P ρ * B)) = _
    rw [rowPermutationDelta_adjSwap, ← mul_assoc, ← map_mul]
    exact rowSwapDelta_perm_upper ν ψ _ hB i

private theorem bottomPivotValue_perm_zero (ν : AddValuation K (WithTop Γ))
    (ρ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    bottomPivotValue ν (permBlock ρ) i = 0 := by
  simpa using bottomPivotValue_perm_upper ν ρ (inUpperBorel_one (n := m + 1) (Q := K)) i

private theorem rowUpperLift_upperUni_input (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : IsUpperUni A.val) (B : U) (t : V ⊗[ℚ] V) :
    rowUpperLift ν ψ B (A, t) = (B * A, t) := by
  change (B * A, t + rowUpperDelta ν ψ B.val A.val) = _
  congr 1
  have hp (i : Fin (m + 1)) : bottomPivotValue ν A.val i = 0 := by
    simpa [permBlock_one, hA.2] using bottomPivotValue_perm_upper ν 1 hA.inUpperBorel i
  simp [rowUpperDelta, hp]

private theorem rowUpperLift_upperUni_left_snd (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B : U} (hB : IsUpperUni B.val) (p : U × (V ⊗[ℚ] V)) :
    (rowUpperLift ν ψ B p).2 = p.2 := by
  change p.2 + rowUpperDelta ν ψ B.val p.1.val = p.2
  simp [rowUpperDelta, hB.2]

/-- Evaluating the lower lift at the identity records the intrinsic exchange tensor. -/
theorem rowLowerLift_exchangeTensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    (rowLowerLift ν ψ A (1, 0)).2 = matrixExchangeTensor ν ψ A := by
  let R := permMatrixUnit K (m + 1) Fin.revPerm
  let J := rowPermutationLift ν ψ m Fin.revPerm
  let C := rowOrderFactor Fin.revPerm A
  have hRR : R * R = 1 := Units.ext permBlock_rev_mul_self
  have hR : R⁻¹ = R := inv_eq_of_mul_eq_one_right hRR
  have hJ : J⁻¹ = J := by
    change (rowPermutationLift ν ψ m Fin.revPerm)⁻¹ = _
    rw [← map_inv]
    rfl
  have h0 : rowPermutationDelta ν ψ Fin.revPerm (1 : U) = 0 := by
    simpa using rowPermutationDelta_perm_upper ν ψ Fin.revPerm 1
      (B := (1 : U)) (inUpperBorel_one (n := m + 1) (Q := K))
  have hδ : rowUpperDelta ν ψ C.val R.val = 0 := by
    have hp (i : Fin (m + 1)) : bottomPivotValue ν R.val i = 0 :=
      bottomPivotValue_perm_zero ν Fin.revPerm i
    simp [rowUpperDelta, hp]
  change ((J * rowUpperLift ν ψ C * J⁻¹) (1, 0)).2 = _
  rw [hJ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change (J (rowUpperLift ν ψ C (rowPermutationLift ν ψ m Fin.revPerm (1, 0)))).2 = _
  rw [rowPermutationLift_apply ν ψ Fin.revPerm 1 0, h0, add_zero, mul_one]
  change (rowPermutationLift ν ψ m Fin.revPerm (C * R, 0 + rowUpperDelta ν ψ C.val R.val)).2 = _
  rw [hδ, add_zero, rowPermutationLift_apply, zero_add]
  have hCR : C * R = R * A := by
    change R⁻¹ * A * R * R = R * A
    rw [mul_assoc (R⁻¹ * A) R R, hRR, mul_one, hR]
  rw [hCR, matrixExchangeTensor_eq_rowPermDelta]

/-- The exchange tensor of a Monge target is exactly the normal-form lift translation. -/
theorem MongeTargetLift.tensor_eq_exchangeTensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (A : MongeTargetLift ν ψ g) :
    A.tensor = matrixExchangeTensor ν ψ A.target := by
  let J := rowPermutationLift ν ψ m Fin.revPerm
  let L := rowUpperLift (n := m + 1) ν ψ
  let Z := L A.left * J * L A.diagonal * L A.right
  have hD : rowPermutationDelta ν ψ Fin.revPerm (A.diagonal * A.right) = 0 := by
    simpa using rowPermutationDelta_perm_upper ν ψ Fin.revPerm 1
      (A.diagUnit.inUpperBorel.mul A.rightUni.inUpperBorel)
  have hz : (Z (1, 0)).2 = 0 := by
    dsimp only [Z, L, J]
    simp only [Equiv.Perm.mul_apply]
    rw [rowUpperLift_upperUni_input ν ψ (A := (1 : U)) isUpperUni_one, mul_one,
      rowUpperLift_upperUni_input ν ψ A.rightUni,
      rowPermutationLift_apply ν ψ Fin.revPerm (A.diagonal * A.right) 0, hD, add_zero]
    exact rowUpperLift_upperUni_left_snd ν ψ A.leftUni _
  have h := congrArg (fun p => (p (1, 0)).2) A.lift_eq
  change (rowLowerLift ν ψ A.target (1, 0)).2 =
    ((rowTensorTranslation (G := U) A.tensor * Z) (1, 0)).2 at h
  rw [rowLowerLift_exchangeTensor ν ψ A.target, Equiv.Perm.mul_apply] at h
  change matrixExchangeTensor ν ψ A.target = (Z (1, 0)).2 + A.tensor at h
  rw [hz, zero_add] at h
  exact h.symm

end Counting
