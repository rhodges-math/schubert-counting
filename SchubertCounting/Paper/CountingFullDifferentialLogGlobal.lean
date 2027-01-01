module

public import SchubertCounting.Paper.CountingFullDifferentialPivotLocal
public import SchubertCounting.Paper.CountingTriangleLatticeGlobal

/-! # The logarithmic exchange tensor under a column swap -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "edgeCost" => logStepCost (R := K)

/-- Pivot values read in a given row order, recorded at the original row labels. -/
noncomputable def orderedLogPivots (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (ρ : Equiv.Perm (Fin (m + 1))) :
    Fin (m + 1) → V :=
  matrixLogPivots D ((permMatrixUnit K (m + 1) ρ)⁻¹ * A) ∘ ρ.symm

/-- In the identity order the ordered logarithmic pivots are the logarithmic pivots of the matrix.
-/
@[simp]
theorem orderedLogPivots_one (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    orderedLogPivots D A 1 = matrixLogPivots D A := by
  simp [orderedLogPivots]
  rfl

/-- Appending an adjacent row exchange composes the pivot readout with that swap. -/
theorem orderedLogPivots_mul_adjSwap (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (ρ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    let P := permMatrixUnit K (m + 1)
    let s := adjSwap (n := m + 1) i
    orderedLogPivots D A (ρ * s) =
      (matrixLogPivots D (P s * ((P ρ)⁻¹ * A)) ∘ s) ∘ ρ.symm := by
  intro P s
  have hs : (P s)⁻¹ = P s := inv_eq_of_mul_eq_one_right
    (Units.ext (permBlock_adjSwap_mul_self (n := m + 1) i))
  unfold orderedLogPivots
  rw [map_mul, _root_.mul_inv_rev, hs, mul_assoc]
  rfl

private theorem orderedLogPivots_local_square (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (ρ : Equiv.Perm (Fin (m + 1))) (i j : Fin m) :
    let A' := A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    let ρ' := ρ * adjSwap (n := m + 1) i
    let a := orderedLogPivots D A ρ
    let b := orderedLogPivots D A ρ'
    let a' := orderedLogPivots D A' ρ
    let b' := orderedLogPivots D A' ρ'
    edgeCost a b + edgeCost b b' = edgeCost a a' + edgeCost a' b' := by
  intro A' ρ' a b a' b'
  let P := permMatrixUnit K (m + 1)
  let B := (P ρ)⁻¹ * A
  let Q := P (adjSwap (n := m + 1) j)
  let S := P (adjSwap (n := m + 1) i)
  let s := adjSwap (n := m + 1) i
  obtain ⟨F⟩ := exists_lowerBruhatForm B
  have h := F.log_row_column_local_cost D i j
  change edgeCost (F.logPivots D) (matrixLogPivots D (S * B) ∘ s) +
    edgeCost (matrixLogPivots D (S * B) ∘ s) (matrixLogPivots D (S * (B * Q)) ∘ s) =
      edgeCost (F.logPivots D) (matrixLogPivots D (B * Q)) +
        edgeCost (matrixLogPivots D (B * Q)) (matrixLogPivots D (S * (B * Q)) ∘ s) at h
  rw [← matrixLogPivots_eq D F] at h
  dsimp only [a, b, a', b', ρ']
  rw [orderedLogPivots_mul_adjSwap, orderedLogPivots_mul_adjSwap]
  dsimp only [orderedLogPivots]
  have hB : (P ρ)⁻¹ * A' = B * Q := by simp only [A', B, P, Q, mul_assoc]
  change edgeCost (matrixLogPivots D B ∘ ρ.symm)
      ((matrixLogPivots D (S * B) ∘ s) ∘ ρ.symm) +
    edgeCost ((matrixLogPivots D (S * B) ∘ s) ∘ ρ.symm)
      ((matrixLogPivots D (S * ((P ρ)⁻¹ * A')) ∘ s) ∘ ρ.symm) =
    edgeCost (matrixLogPivots D B ∘ ρ.symm)
      (matrixLogPivots D ((P ρ)⁻¹ * A') ∘ ρ.symm) +
    edgeCost (matrixLogPivots D ((P ρ)⁻¹ * A') ∘ ρ.symm)
      ((matrixLogPivots D (S * ((P ρ)⁻¹ * A')) ∘ s) ∘ ρ.symm)
  have hAB := F.log_row_pivotEdge D i
  rw [← matrixLogPivots_eq D F] at hAB
  have hAA' := matrix_log_column_edge D B j
  have hBB' : LogPivotEdge (matrixLogPivots D (S * B) ∘ s)
      (matrixLogPivots D (S * (B * Q)) ∘ s) := by
    simpa only [mul_assoc] using (matrix_log_column_edge D (S * B) j).comp s
  obtain ⟨G⟩ := exists_lowerBruhatForm (B * Q)
  have hA'B' := G.log_row_pivotEdge D i
  rw [← matrixLogPivots_eq D G] at hA'B'
  rw [hB, logStepCost_comp hAB, logStepCost_comp hBB', logStepCost_comp hAA',
      logStepCost_comp hA'B']
  exact h

/-- Summing the local squares along a row reversal leaves only the column edges at the two
ends of the reversal. -/
private theorem log_column_change_telescoping {r : ℕ} (a b : ℕ → Fin (m + 1) → V)
    (h : ∀ i < r, edgeCost (a i) (a (i + 1)) + edgeCost (a (i + 1)) (b (i + 1)) =
      edgeCost (a i) (b i) + edgeCost (b i) (b (i + 1))) :
    (∑ i ∈ Finset.range r, edgeCost (b i) (b (i + 1))) -
      (∑ i ∈ Finset.range r, edgeCost (a i) (a (i + 1))) =
        edgeCost (a r) (b r) - edgeCost (a 0) (b 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hp := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self r)))
      have he : edgeCost (b r) (b (r + 1)) - edgeCost (a r) (a (r + 1)) =
          edgeCost (a (r + 1)) (b (r + 1)) - edgeCost (a r) (b r) := by
        calc
          _ = (edgeCost (a r) (b r) + edgeCost (b r) (b (r + 1))) -
              (edgeCost (a r) (a (r + 1)) + edgeCost (a r) (b r)) := by abel
          _ = _ := by rw [← h r (Nat.lt_succ_self r)]; abel
      simp only [Finset.sum_range_succ]
      rw [add_sub_add_comm, hp, he]
      abel

/-- The exchange tensor obtained by reading the chosen reversing word from left to right. -/
noncomputable def matrixLogExchangeTensor (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) : V ⊗[K] V :=
  let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  ∑ i ∈ Finset.range word.length,
    edgeCost (orderedLogPivots D A (wordPerm (word.take i)))
      (orderedLogPivots D A (wordPerm (word.take (i + 1))))

/-- An adjacent column swap changes the matrix exchange tensor by the difference of the
reverse-order and identity-order edge contributions. -/
theorem matrix_log_column_change (D : Derivation k K V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (j : Fin m) :
    let A' := A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    matrixLogExchangeTensor D A' - matrixLogExchangeTensor D A =
      edgeCost (orderedLogPivots D A Fin.revPerm) (orderedLogPivots D A' Fin.revPerm) -
        edgeCost (matrixLogPivots D A) (matrixLogPivots D A') := by
  intro A'
  let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  let ρ := fun i => wordPerm (word.take i)
  have hstep (i) (hi : i < word.length) : ρ (i + 1) = ρ i * adjSwap (n := m + 1) word[i] := by
    change wordPerm (word.take (i + 1)) = wordPerm (word.take i) * _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append]
    simp [wordPerm]
  have h := log_column_change_telescoping (r := word.length)
    (fun i => orderedLogPivots D A (ρ i)) (fun i => orderedLogPivots D A' (ρ i))
    (fun i hi => by rw [hstep i hi]; exact orderedLogPivots_local_square D A (ρ i) word[i] j)
  have hρ₀ : ρ 0 = 1 := rfl
  have hρr : ρ word.length = Fin.revPerm := by
    change wordPerm (word.take word.length) = Fin.revPerm
    rw [List.take_length, wordPerm_insertionWord]
  rw [hρ₀, hρr, orderedLogPivots_one, orderedLogPivots_one] at h
  exact h

end Counting
