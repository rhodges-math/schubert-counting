module

public import SchubertCounting.Paper.CountingTriangleLatticeLocal

/-! # The change of the exchange tensor under a column swap -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- Pivot values read in a given row order, recorded at the original row labels. -/
noncomputable def orderedPivotValues (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (ρ : Equiv.Perm (Fin (m + 1))) :
    Fin (m + 1) → V :=
  matrixPivotValues ν ψ ((permMatrixUnit K (m + 1) ρ)⁻¹ * A) ∘ ρ.symm

omit [Module ℚ V] in
/-- The ordered pivot values at the identity order are the matrix pivot values. -/
@[simp]
theorem orderedPivotValues_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    orderedPivotValues ν ψ A 1 = matrixPivotValues ν ψ A := by
  simp [orderedPivotValues]
  rfl

omit [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- Simultaneously relabeling both endpoints preserves the edge contribution. -/
theorem pivotStepCost_comp (a b : Fin (m + 1) → V) (ρ : Equiv.Perm (Fin (m + 1))) :
    pivotStepCost (a ∘ ρ) (b ∘ ρ) = pivotStepCost a b := by
  unfold pivotStepCost pivotPairing
  congr 1
  exact Equiv.sum_comp ρ (fun i => (a i + b i) ⊗ₜ[ℚ] (b i - a i))

omit [Module ℚ V] in
/-- Appending an adjacent row exchange composes the pivot readout with that swap. -/
theorem orderedPivotValues_mul_adjSwap (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (ρ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    let P := permMatrixUnit K (m + 1)
    let s := adjSwap (n := m + 1) i
    orderedPivotValues ν ψ A (ρ * s) =
      (matrixPivotValues ν ψ (P s * ((P ρ)⁻¹ * A)) ∘ s) ∘ ρ.symm := by
  intro P s
  have hs : (P s)⁻¹ = P s := inv_eq_of_mul_eq_one_right
    (Units.ext (permBlock_adjSwap_mul_self (n := m + 1) i))
  unfold orderedPivotValues
  rw [map_mul, _root_.mul_inv_rev, hs, mul_assoc]
  rfl

private theorem orderedPivotValues_local_square (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (ρ : Equiv.Perm (Fin (m + 1))) (i j : Fin m) :
    let A' := A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    let ρ' := ρ * adjSwap (n := m + 1) i
    let a := orderedPivotValues ν ψ A ρ
    let b := orderedPivotValues ν ψ A ρ'
    let a' := orderedPivotValues ν ψ A' ρ
    let b' := orderedPivotValues ν ψ A' ρ'
    pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' := by
  intro A' ρ' a b a' b'
  let P := permMatrixUnit K (m + 1)
  let B := (P ρ)⁻¹ * A
  let Q := P (adjSwap (n := m + 1) j)
  let S := P (adjSwap (n := m + 1) i)
  let s := adjSwap (n := m + 1) i
  obtain ⟨F⟩ := exists_lowerBruhatForm B
  have h := F.row_column_local_cost ν ψ i j
  change pivotStepCost (F.pivotValues ν ψ) (matrixPivotValues ν ψ (S * B) ∘ s) +
    pivotStepCost (matrixPivotValues ν ψ (S * B) ∘ s) (matrixPivotValues ν ψ (S * (B * Q)) ∘ s) =
      pivotStepCost (F.pivotValues ν ψ) (matrixPivotValues ν ψ (B * Q)) +
        pivotStepCost (matrixPivotValues ν ψ (B * Q)) (matrixPivotValues ν ψ (S * (B * Q)) ∘ s) at h
  rw [← matrixPivotValues_eq ν ψ F] at h
  dsimp only [a, b, a', b', ρ']
  rw [orderedPivotValues_mul_adjSwap, orderedPivotValues_mul_adjSwap]
  dsimp only [orderedPivotValues]
  have hB : (P ρ)⁻¹ * A' = B * Q := by simp only [A', B, P, Q, mul_assoc]
  change pivotStepCost (matrixPivotValues ν ψ B ∘ ρ.symm)
      ((matrixPivotValues ν ψ (S * B) ∘ s) ∘ ρ.symm) +
    pivotStepCost ((matrixPivotValues ν ψ (S * B) ∘ s) ∘ ρ.symm)
      ((matrixPivotValues ν ψ (S * ((P ρ)⁻¹ * A')) ∘ s) ∘ ρ.symm) =
    pivotStepCost (matrixPivotValues ν ψ B ∘ ρ.symm)
      (matrixPivotValues ν ψ ((P ρ)⁻¹ * A') ∘ ρ.symm) +
    pivotStepCost (matrixPivotValues ν ψ ((P ρ)⁻¹ * A') ∘ ρ.symm)
      ((matrixPivotValues ν ψ (S * ((P ρ)⁻¹ * A')) ∘ s) ∘ ρ.symm)
  simpa only [hB, pivotStepCost_comp] using h

/-- The exchange tensor obtained by reading the chosen reversing word from left to right. -/
noncomputable def matrixExchangeTensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) : V ⊗[ℚ] V :=
  let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  ∑ i ∈ Finset.range word.length,
    pivotStepCost (orderedPivotValues ν ψ A (wordPerm (word.take i)))
      (orderedPivotValues ν ψ A (wordPerm (word.take (i + 1))))

/-- An adjacent column swap changes the matrix exchange tensor by the difference of the
reverse-order and identity-order edge contributions. -/
theorem matrix_column_change (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (j : Fin m) :
    let A' := A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    matrixExchangeTensor ν ψ A' - matrixExchangeTensor ν ψ A =
      pivotStepCost (orderedPivotValues ν ψ A Fin.revPerm) (orderedPivotValues ν ψ A' Fin.revPerm) -
        pivotStepCost (matrixPivotValues ν ψ A) (matrixPivotValues ν ψ A') := by
  intro A'
  let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  let ρ := fun i => wordPerm (word.take i)
  have hstep (i) (hi : i < word.length) : ρ (i + 1) = ρ i * adjSwap (n := m + 1) word[i] := by
    change wordPerm (word.take (i + 1)) = wordPerm (word.take i) * _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append]
    simp [wordPerm]
  have h := column_change_telescoping (r := word.length)
    (fun i => orderedPivotValues ν ψ A (ρ i)) (fun i => orderedPivotValues ν ψ A' (ρ i))
    (fun i hi => by rw [hstep i hi]; exact orderedPivotValues_local_square ν ψ A (ρ i) word[i] j)
  have hρ₀ : ρ 0 = 1 := rfl
  have hρr : ρ word.length = Fin.revPerm := by
    change wordPerm (word.take word.length) = Fin.revPerm
    rw [List.take_length, wordPerm_insertionWord]
  rw [hρ₀, hρr, orderedPivotValues_one, orderedPivotValues_one] at h
  exact h

end Counting
