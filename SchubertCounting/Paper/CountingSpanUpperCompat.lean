module

public import SchubertCounting.Paper.CountingSpanUpperAdj
public import SchubertCounting.Paper.CountingSpanUpperDiag

/-! # Adjacent compatibility of upper triangular lifts -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- A diagonal matrix with a nonzero diagonal, as a matrix unit. -/
def upperDiagonalUnit (d : Fin n → K) (h : ∀ i, d i ≠ 0) :
    (Matrix (Fin n) (Fin n) K)ˣ where
  val := diagonal d
  inv := diagonal fun i => (d i)⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (h _), diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (h _), diagonal_one]

/-- The inverse of a triangular unit belongs to the same upper Borel. -/
theorem InUpperBorel.unit_inv_mem {B : (Matrix (Fin n) (Fin n) K)ˣ}
    (hB : InUpperBorel B.val) : InUpperBorel B.inv := by
  obtain ⟨C, hC, h1, -⟩ := hB.exists_inv
  have hmul : B.val * B.inv = 1 := B.val_inv
  have he : C = B.inv := by
    calc C = C * (B.val * B.inv) := by rw [hmul, Matrix.mul_one]
      _ = B.inv := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  exact he ▸ hC

/-- An upper triangular unit is a diagonal unit times an upper unitriangular unit. -/
theorem upperUnit_diag_mul {B : (Matrix (Fin n) (Fin n) K)ˣ} (hB : InUpperBorel B.val) :
    ∃ D U : (Matrix (Fin n) (Fin n) K)ˣ, IsDiagUnit D.val ∧ IsUpperUni U.val ∧ B = D * U := by
  let D := upperDiagonalUnit (fun i => B.val i i) (fun i => (hB.2 i).ne_zero)
  let U := D⁻¹ * B
  have hD : IsDiagUnit D.val :=
    ⟨fun _ _ h => diagonal_apply_ne _ h, fun i => by simpa [D, upperDiagonalUnit] using hB.2 i⟩
  refine ⟨D, U, hD, ⟨?_, fun i => ?_⟩, ?_⟩
  · exact (hD.inUpperBorel.unit_inv_mem.mul hB).1
  · change (diagonal (fun j => (B.val j j)⁻¹) * B.val) i i = 1
    rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hB.2 i).ne_zero]
  · simp [U, ← mul_assoc]

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

/-- The lift of a product with an upper unitriangular right factor has zero product correction. -/
theorem rowUpperLift_mul_unitri_right (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {B U : (Matrix (Fin n) (Fin n) K)ˣ} (hB : InUpperBorel B.val) (hU : IsUpperUni U.val) :
    rowUpperLift ν ψ B * rowUpperLift ν ψ U = rowUpperLift ν ψ (B * U) := by
  have hzero : rowDiagTensor ν ψ B.val U.val = 0 := by simp [rowDiagTensor, hU.2]
  have hid : rowTensorTranslation (G := (Matrix (Fin n) (Fin n) K)ˣ) (0 : V ⊗[ℚ] V) = 1 := by
    ext p : 1
    change (1 * p.1, p.2 + 0) = p
    simp
  rw [rowUpperLift_mul ν ψ hB hU.inUpperBorel, hzero, hid, one_mul]

/-- Conjugation by an adjacent swap is compatible with triangular lifts when the conjugate
remains upper triangular. -/
theorem rowSwapPerm_mul_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin (n - 1)) {B C : (Matrix (Fin n) (Fin n) K)ˣ}
    (hB : InUpperBorel B.val) (hC : InUpperBorel C.val)
    (hBC : permMatrixUnit K n (adjSwap i) * B = C * permMatrixUnit K n (adjSwap i)) :
    rowSwapPerm ν ψ i * rowUpperLift ν ψ B = rowUpperLift ν ψ C * rowSwapPerm ν ψ i := by
  let P := permMatrixUnit K n (adjSwap i)
  have hPP : P * P = 1 := Units.ext (permBlock_adjSwap_mul_self i)
  have hPinv : P⁻¹ = P := inv_eq_of_mul_eq_one_right hPP
  obtain ⟨D, U, hD, hU, he⟩ := upperUnit_diag_mul hB
  let D' := P * D * P⁻¹
  let U' := P * U * P⁻¹
  have hD' : IsDiagUnit D'.val := by
    rw [show D'.val = permBlock (adjSwap i) * D.val * permBlock (adjSwap i) by
      simp [D', hPinv]; rfl]
    exact isDiagUnit_adjSwap_conj hD i
  have he' : C = D' * U' := by
    calc C = P * B * P⁻¹ := by rw [show P * B = C * P from hBC, mul_assoc, mul_inv_cancel, mul_one]
      _ = D' * U' := by rw [he]; simp [D', U', mul_assoc]
  have hU' : IsUpperUni U'.val := by
    refine ⟨?_, fun j => ?_⟩
    · have h : U' = D'⁻¹ * C := by rw [he', ← mul_assoc, inv_mul_cancel, one_mul]
      rw [h]
      exact (hD'.inUpperBorel.unit_inv_mem.mul hC).1
    · have huv : U'.val = permBlock (adjSwap i) * U.val * permBlock (adjSwap i) := by
        simp [U', hPinv]
        rfl
      rw [huv, diag_adjSwap_conj, hU.2]
  have hDcomm : P * D = D' * P := by simp [D', mul_assoc]
  have hUcomm : P * U = U' * P := by simp [U', mul_assoc]
  rw [he, he', ← rowUpperLift_mul_unitri_right ν ψ hD.inUpperBorel hU,
    ← rowUpperLift_mul_unitri_right ν ψ hD'.inUpperBorel hU', ← mul_assoc,
    rowSwapPerm_mul_diag ν ψ i hD hDcomm, mul_assoc, rowSwapPerm_mul_upperUni ν ψ i hU hU' hUcomm,
    ← mul_assoc]

end Counting
