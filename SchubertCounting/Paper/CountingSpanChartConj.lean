module

public import SchubertCounting.Paper.CountingSpanDiagLiftBasic
public import SchubertCounting.Paper.CountingValuedChartRoot

/-! # Changing the order of a triangular lift by a permutation -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- Reading a conjugated factor in the conjugated order preserves its entries. -/
theorem rowOrderFactor_conj (σ τ : Equiv.Perm (Fin (m + 1)))
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    rowOrderFactor (σ * τ)
      (permMatrixUnit K (m + 1) σ * B * (permMatrixUnit K (m + 1) σ)⁻¹) =
        rowOrderFactor τ B := by
  simp [rowOrderFactor, map_mul, _root_.mul_inv_rev, mul_assoc]

/-- A permutation lift transports triangular lifts to the conjugated order. -/
theorem rowTriangularLift_conj_perm (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ τ : Equiv.Perm (Fin (m + 1))) (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    rowPermutationLift ν ψ m σ * rowTriangularLift ν ψ τ B *
        (rowPermutationLift ν ψ m σ)⁻¹ =
      rowTriangularLift ν ψ (σ * τ)
        (permMatrixUnit K (m + 1) σ * B * (permMatrixUnit K (m + 1) σ)⁻¹) := by
  unfold rowTriangularLift
  rw [rowOrderFactor_conj]
  simp only [map_mul, _root_.mul_inv_rev, mul_assoc]

/-- A permutation may transport a factor between any two orders containing it and its conjugate. -/
theorem rowPermutationLift_mul_triangular (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ τ ρ : Equiv.Perm (Fin (m + 1))) {B C : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hBC : permMatrixUnit K (m + 1) σ * B * (permMatrixUnit K (m + 1) σ)⁻¹ = C)
    (hB : InUpperBorel (rowOrderFactor τ B).val)
    (hC : InUpperBorel (rowOrderFactor ρ C).val) :
    rowPermutationLift ν ψ m σ * rowTriangularLift ν ψ τ B =
      rowTriangularLift ν ψ ρ C * rowPermutationLift ν ψ m σ := by
  have hC' : InUpperBorel (rowOrderFactor (σ * τ) C).val := by
    rwa [← hBC, rowOrderFactor_conj]
  have he := rowTriangularLift_conj_perm ν ψ σ τ B
  rw [hBC, rowTriangularLift_eq ν ψ (σ * τ) ρ C hC' hC] at he
  rw [← he, mul_assoc, inv_mul_cancel, mul_one]

/-- Reversing both coordinates of a lower unitriangular unit gives an upper unitriangular unit. -/
theorem rowOrderFactor_rev_upperUni {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hB : IsLowerUni B.val) : IsUpperUni (rowOrderFactor Fin.revPerm B).val := by
  let P := permMatrixUnit K (m + 1) Fin.revPerm
  have hP : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext permBlock_rev_mul_self)
  have he : (rowOrderFactor Fin.revPerm B).val = permBlock Fin.revPerm * B.val *
      permBlock Fin.revPerm := by
    change (P⁻¹ * B * P).val = _
    rw [hP]
    rfl
  rw [he]
  refine ⟨fun r c h => ?_, fun k => ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    change B.val r.rev c.rev = 0
    exact hB.1 _ _ (Fin.rev_lt_rev.mpr h)
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hB.2 _

/-- The lower lift of a product with a unitriangular right factor has zero product correction. -/
theorem rowLowerLift_mul_unitri (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B C : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hB : IsLowerUni B.val)
    (hC : IsLowerUni C.val) :
    rowLowerLift ν ψ B * rowLowerLift ν ψ C = rowLowerLift ν ψ (B * C) := by
  have hB' := rowOrderFactor_rev_upperUni hB
  have hC' := rowOrderFactor_rev_upperUni hC
  have hzero : rowDiagTensor ν ψ (rowOrderFactor Fin.revPerm B).val
      (rowOrderFactor Fin.revPerm C).val = 0 := by
    simp [rowDiagTensor, hC'.2]
  simp only [rowLowerLift, rowTriangularLift_mul ν ψ Fin.revPerm B C hB'.inUpperBorel
    hC'.inUpperBorel, hzero, rowTensorTranslation_zero, one_mul]

variable {n : ℕ}

/-- Permutation conjugation reindexes the two support positions of a shear. -/
theorem shearMatrixUnit_conj_perm (σ : Equiv.Perm (Fin n)) {r c : Fin n}
    (h : r ≠ c) (q : K) :
    permMatrixUnit K n σ * shearMatrixUnit h q * (permMatrixUnit K n σ)⁻¹ =
      shearMatrixUnit (fun e => h (σ.injective e)) q := by
  apply Units.ext
  change permBlock σ * shear r c q * permBlock σ⁻¹ = shear (σ r) (σ c) q
  rw [permBlock_mul_shear, Matrix.mul_assoc, permBlock_mul, mul_inv_cancel, permBlock_one,
    Matrix.mul_one]

end Counting
