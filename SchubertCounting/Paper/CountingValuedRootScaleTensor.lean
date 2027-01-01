module

public import SchubertCounting.Paper.CountingValuedRootRescale

/-! # The diagonal pairings in the simple-root rescaling -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The diagonal factor of the unit root has zero value at every position. -/
theorem val0_simpleDiagonal_one (ν : AddValuation K (WithTop Γ))
    (i : Fin (n - 1)) (j : Fin n) :
    val0 ν ((simpleDiagonalUnit i (one_ne_zero : (1 : K) ≠ 0)).val j j) = 0 := by
  change val0 ν (diagonal (simpleDiagonalEntries i (1 : K)) j j) = 0
  rw [diagonal_apply_eq]
  unfold simpleDiagonalEntries
  split_ifs <;> simp

/-- Only the scaled coordinate contributes to the diagonal self pairing. -/
theorem rowDiagTensor_simpleRescale_self (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    rowDiagTensor ν ψ (simpleRescaleUnit i hq).val (simpleRescaleUnit i hq).val =
      ψ (val0 ν q) ⊗ₜ[ℚ] ψ (val0 ν q) := by
  unfold rowDiagTensor
  rw [Finset.sum_eq_single (letterRight i)]
  · change ψ (val0 ν (diagonal (simpleRescaleEntries i q) (letterRight i) (letterRight i))) ⊗ₜ[ℚ]
      ψ (val0 ν (diagonal (simpleRescaleEntries i q) (letterRight i) (letterRight i))) = _
    simp [simpleRescaleEntries]
  · intro k _ hk
    change ψ (val0 ν (diagonal (simpleRescaleEntries i q) k k)) ⊗ₜ[ℚ]
      ψ (val0 ν (diagonal (simpleRescaleEntries i q) k k)) = 0
    simp [simpleRescaleEntries, hk]
  · simp

/-- Pairing a diagonal rescaling with the unit-root diagonal contributes zero. -/
theorem rowDiagTensor_rescale_unit_diag_zero (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    rowDiagTensor ν ψ (simpleRescaleUnit i hq).val
      (simpleDiagonalUnit i (one_ne_zero : (1 : K) ≠ 0)).val = 0 := by
  simp [rowDiagTensor, val0_simpleDiagonal_one]

/-- The scaled position and the permuted inverse-scaled position are disjoint, so they have
zero diagonal pairing. -/
theorem rowDiagTensor_rescale_swap_inv_zero (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    rowDiagTensor ν ψ
      (simpleRescaleUnit i hq * simpleDiagonalUnit i (one_ne_zero : (1 : K) ≠ 0)).val
      (permMatrixUnit K n (adjSwap i) * (simpleRescaleUnit i hq)⁻¹ *
        permMatrixUnit K n (adjSwap i)).val = 0 := by
  rw [simpleRescaleUnit_swap_inv_val]
  unfold rowDiagTensor
  apply Finset.sum_eq_zero
  intro k _
  change ψ (val0 ν ((diagonal (simpleRescaleEntries i q) *
    diagonal (simpleDiagonalEntries i (1 : K))) k k)) ⊗ₜ[ℚ]
      ψ (val0 ν (diagonal (fun j => (simpleRescaleEntries i q (adjSwap i j))⁻¹) k k)) = 0
  rw [Matrix.diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq]
  by_cases hk : k = letterRight i
  · subst k
    have hL : adjSwap i (letterRight i) = letterLeft i := Equiv.swap_apply_right _ _
    simp [simpleRescaleEntries, hL, letterLeft_ne_letterRight i]
  · have hz : simpleRescaleEntries i q k = 1 := by simp [simpleRescaleEntries, hk]
    have hv : val0 ν (simpleDiagonalEntries i (1 : K) k) = 0 := by
      simpa only [simpleDiagonalUnit, upperDiagonalUnit, diagonal_apply_eq] using
        val0_simpleDiagonal_one (n := n) ν i k
    rw [hz, one_mul, hv, map_zero, TensorProduct.zero_tmul]

end Counting
