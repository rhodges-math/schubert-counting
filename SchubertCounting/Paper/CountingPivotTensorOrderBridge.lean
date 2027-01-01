module

public import SchubertCounting.Paper.CountingTriangleLatticeDivisionColumnChange
public import SchubertCounting.Paper.CountingTriangleLatticeLiftBridge

/-! # The reversal-order bridge for the valued pivot tensor -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- Over a field, the two pivot constructions agree in every row order. -/
theorem divisionRingPivotValues_eq_ordered
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U)
    (ρ : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ A ρ = orderedPivotValues ν ψ A ρ := by
  obtain ⟨F⟩ := exists_lowerBruhatForm ((permMatrixUnit K (m + 1) ρ)⁻¹ * A)
  rw [divisionRingOrderedPivotValues_eq ν ψ A ρ F, orderedPivotValues, matrixPivotValues_eq ν ψ F]

private theorem rev_mul_adjSwap_pivotTensor (i : Fin m) :
    Fin.revPerm * adjSwap (n := m + 1) i = adjSwap (n := m + 1) i.rev * Fin.revPerm := by
  have hL : (letterLeft (n := m + 1) i).rev = letterRight (n := m + 1) i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev, letterLeft, letterRight, Fin.val_mk]
    omega
  have hR : (letterRight (n := m + 1) i).rev = letterLeft (n := m + 1) i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev, letterLeft, letterRight, Fin.val_mk]
    omega
  unfold adjSwap
  rw [Equiv.mul_swap_eq_swap_mul]
  change Equiv.swap (letterLeft (n := m + 1) i).rev (letterRight (n := m + 1) i).rev * _ = _
  rw [hL, hR, Equiv.swap_comm]

private theorem wordPerm_reverse_pivotTensor {n : ℕ} (word : List (Fin (n - 1))) :
    wordPerm (n := n) word.reverse = (wordPerm word)⁻¹ := by
  induction word with
  | nil => simp [wordPerm]
  | cons i word ih =>
    rw [List.reverse_cons, wordPerm_append, wordPerm_singleton, ih]
    change (wordPerm word)⁻¹ * adjSwap i = (adjSwap i * wordPerm word)⁻¹
    rw [_root_.mul_inv_rev, adjSwap, Equiv.swap_inv]

variable [Module ℚ V]

/-- Over a field, the pivot tensor along a row-exchange path is the translation
assigned by the permutation lift to its endpoint. -/
theorem divisionRingExchangeAlong_eq_permDelta
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) (word : List (Fin m)) :
    divisionRingExchangeTensorAlong ν ψ A word =
      rowPermutationDelta ν ψ (Fin.revPerm * (wordPerm (n := m + 1) word)⁻¹ * Fin.revPerm)
        (permMatrixUnit K (m + 1) Fin.revPerm * A) := by
  let P := permMatrixUnit K (m + 1)
  let R := Fin.revPerm (n := m + 1)
  let B := P R * A
  let ρ (i : ℕ) : Equiv.Perm (Fin (m + 1)) := wordPerm (n := m + 1) (word.take i)
  let σ (i : ℕ) := R * (ρ i)⁻¹ * R
  let F (i : ℕ) := rowPermutationDelta ν ψ (σ i) B
  have hRR : R * R = 1 := Equiv.ext Fin.rev_rev
  have hPR : P R * P R = 1 := Units.ext permBlock_rev_mul_self
  have hπ (i) (hi : i < word.length) : ρ (i + 1) = ρ i * adjSwap (n := m + 1) word[i] := by
    change wordPerm (n := m + 1) (word.take (i + 1)) = wordPerm (n := m + 1) (word.take i) * _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append, wordPerm_singleton]
  have hσ (i) (hi : i < word.length) : σ (i + 1) = adjSwap (n := m + 1) word[i].rev * σ i := by
    change R * (ρ (i + 1))⁻¹ * R = _ * (R * (ρ i)⁻¹ * R)
    rw [hπ i hi, _root_.mul_inv_rev,
      show (adjSwap (n := m + 1) word[i])⁻¹ = adjSwap (n := m + 1) word[i] from rfl,
      ← mul_assoc R (adjSwap (n := m + 1) word[i]) (ρ i)⁻¹, rev_mul_adjSwap_pivotTensor]
    simp only [R, mul_assoc]
  have hB (i) : P (σ i) * B = P R * ((P (ρ i))⁻¹ * A) := by
    change P (R * (ρ i)⁻¹ * R) * (P R * A) = _
    rw [map_mul, map_mul, map_inv]
    calc
      _ = P R * (P (ρ i))⁻¹ * (P R * P R) * A := by simp only [mul_assoc]
      _ = _ := by rw [hPR, mul_one, mul_assoc]
  have hstep (i) (hi : i < word.length) :
      pivotStepCost (divisionRingOrderedPivotValues ν ψ A (ρ i))
          (divisionRingOrderedPivotValues ν ψ A (ρ (i + 1))) = F (i + 1) - F i := by
    rw [divisionRingPivotValues_eq_ordered,
      divisionRingPivotValues_eq_ordered, hπ i hi, orderedPivotValues_mul_adjSwap]
    change pivotStepCost (matrixPivotValues ν ψ ((P (ρ i))⁻¹ * A) ∘ (ρ i).symm)
      ((matrixPivotValues ν ψ (P (adjSwap (n := m + 1) word[i]) * ((P (ρ i))⁻¹ * A)) ∘
        adjSwap (n := m + 1) word[i]) ∘ (ρ i).symm) = _
    rw [pivotStepCost_comp, matrixRowSwap_cost]
    change rowSwapDelta (n := m + 1) ν ψ (P R * ((P (ρ i))⁻¹ * A)).val word[i].rev =
      rowPermutationDelta ν ψ (σ (i + 1)) B - rowPermutationDelta ν ψ (σ i) B
    rw [hσ i hi, rowPermutationDelta_mul, hB i, rowPermutationDelta_adjSwap, add_sub_cancel_left]
  have h0 : σ 0 = 1 := by
    change R * (wordPerm (n := m + 1) (word.take 0))⁻¹ * R = 1
    simpa only [List.take_zero, wordPerm, List.map_nil, List.prod_nil, inv_one, mul_one] using hRR
  have hEnd : ρ word.length = wordPerm (n := m + 1) word := by
    change wordPerm (n := m + 1) (word.take word.length) = wordPerm (n := m + 1) word
    rw [List.take_length]
  unfold divisionRingExchangeTensorAlong
  change (∑ i ∈ Finset.range word.length, pivotStepCost (divisionRingOrderedPivotValues ν ψ A (ρ i))
      (divisionRingOrderedPivotValues ν ψ A (ρ (i + 1)))) =
    rowPermutationDelta ν ψ (R * (wordPerm (n := m + 1) word)⁻¹ * R) B
  calc
    _ = ∑ i ∈ Finset.range word.length, (F (i + 1) - F i) :=
      Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_range_sub]
      change rowPermutationDelta ν ψ (σ word.length) B - rowPermutationDelta ν ψ (σ 0) B = _
      rw [h0, show σ word.length = R * (wordPerm (n := m + 1) word)⁻¹ * R from
        congrArg (fun p => R * p⁻¹ * R) hEnd]
      simp [rowPermutationDelta]

/-- The right-to-left exchange tensor in the manuscript agrees over fields
with the tensor used in the wedge and differential computations. -/
theorem divisionRingExchangeTensor_eq_matrix
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    divisionRingExchangeTensor ν ψ A = matrixExchangeTensor ν ψ A := by
  let R := Fin.revPerm (n := m + 1)
  have hRR : R * R = 1 := Equiv.ext Fin.rev_rev
  change divisionRingExchangeTensorAlong ν ψ A (insertionWord R).reverse = _
  rw [divisionRingExchangeAlong_eq_permDelta,
    matrixExchangeTensor_eq_rowPermDelta,
    wordPerm_reverse_pivotTensor, wordPerm_insertionWord, inv_inv]
  change rowPermutationDelta ν ψ (R * R * R) _ = _
  rw [hRR, one_mul]

end Counting
