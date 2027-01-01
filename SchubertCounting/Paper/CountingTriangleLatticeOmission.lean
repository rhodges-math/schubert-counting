module

public import SchubertCounting.Paper.CountingTriangleLatticeCovariance
public import SchubertCounting.Paper.CountingTriangleLatticeTrace

/-! # The exchange tensor from a flag's omission increments -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

omit [Module ℚ V] in
private theorem reversePivots_upper_word (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : InUpperBorel A.val) (σ : Equiv.Perm (Fin (m + 1))) :
    orderedPivotValues ν ψ (A * permMatrixUnit K (m + 1) σ) Fin.revPerm =
      matrixDiagonalValues ν ψ A := by
  rw [orderedPivotValues_reverse_mul_upper ν ψ hA]
  have h := orderedPivotValues_perm_upper ν ψ σ Fin.revPerm
    (B := (1 : U)) (inUpperBorel_one (n := m + 1) (Q := K))
  have h1 : matrixDiagonalValues ν ψ (1 : U) = 0 := by
    funext i
    simp [matrixDiagonalValues]
  rw [mul_one, h1] at h
  rw [h]
  change (0 : Fin (m + 1) → V) + matrixDiagonalValues ν ψ A = _
  exact zero_add _

/-- For an upper initial matrix the reverse-order pivots stay fixed along the changed
columns, leaving just the negative lower-pivot contributions. -/
theorem matrixExchangeTensor_upper_word (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : InUpperBorel A.val) (word : List (Fin m)) :
    matrixExchangeTensor ν ψ (A * permMatrixUnit K (m + 1) (wordPerm word)) =
      -columnLowerCost ν ψ A word := by
  let C := columnPrefixMatrix A word
  let F := fun i => matrixExchangeTensor ν ψ (C i)
  let d := fun i => matrixPivotValues ν ψ (C i)
  have h0 : C 0 = A := by simp [C, columnPrefixMatrix, wordPerm]
  have hf₀ : F 0 = 0 := by
    change matrixExchangeTensor ν ψ (C 0) = 0
    rw [h0]
    simpa using matrixExchangeTensor_perm_upper ν ψ 1 hA
  have hEnd : C word.length = A * permMatrixUnit K (m + 1) (wordPerm word) := by
    change A * permMatrixUnit K (m + 1) (wordPerm (word.take word.length)) = _
    rw [List.take_length]
  have hstep (i) (hi : i < word.length) :
      C (i + 1) = C i * permMatrixUnit K (m + 1) (adjSwap word[i]) := by
    change A * permMatrixUnit K (m + 1) (wordPerm (word.take (i + 1))) =
      A * permMatrixUnit K (m + 1) (wordPerm (word.take i)) *
        permMatrixUnit K (m + 1) (adjSwap word[i])
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append, map_mul, mul_assoc]
    simp [wordPerm]
  have hp (i) : orderedPivotValues ν ψ (C i) Fin.revPerm = matrixDiagonalValues ν ψ A :=
    reversePivots_upper_word ν ψ hA _
  have hd (i) (hi : i < word.length) : F (i + 1) - F i = -pivotStepCost (d i) (d (i + 1)) := by
    have ht := matrix_column_change ν ψ (C i) word[i]
    change matrixExchangeTensor ν ψ (C i * permMatrixUnit K (m + 1) (adjSwap word[i])) -
      matrixExchangeTensor ν ψ (C i) = _
      at ht
    rw [← hstep i hi, hp i, hp (i + 1)] at ht
    simpa [pivotStepCost, F, d] using ht
  rw [← hEnd]
  change F word.length = _
  calc
    _ = F word.length - F 0 := by rw [hf₀, sub_zero]
    _ = ∑ i ∈ Finset.range word.length, (F (i + 1) - F i) :=
      (Finset.sum_range_sub F word.length).symm
    _ = _ := by
      rw [columnLowerCost, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.mp hi)

/-- A distinguished product obtained from an upper representative comes with the
omission trace from reverse to identity pivot order. Its exchange tensor is the negative
sum of the paired omission increments. -/
theorem exists_omission_tensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : InUpperBorel A.val) (word : List (Fin m)) :
    let X := A * permMatrixUnit K (m + 1) (wordPerm word)
    ∃ (s : List DeodharStep) (q : ℕ → K) (B : U) (η : List V),
      s.length = word.length ∧ DeodharValid (1 : Equiv.Perm (Fin (m + 1))) word s ∧
      DeodharStayNonzero s q ∧ InUpperBorel B.val ∧
      X.val = deodharProd (n := m + 1) word s q * B.val ∧
      PivotTrace (orderedPivotValues ν ψ X Fin.revPerm) (matrixPivotValues ν ψ X)
        (chartOmissionValues ν ψ s q) η ∧ matrixExchangeTensor ν ψ X =
          -(List.zipWith (fun u v => u ⊗ₜ[ℚ] v) (chartOmissionValues ν ψ s q) η).sum := by
  intro X
  let F : LowerBruhatForm (m := m) (K := K) A :=
    ⟨1, 1, A, isLowerUni_one, hA, by simp⟩
  obtain ⟨s, q, B, η, hs, hv, hn, hB, hprod, htrace, hcost⟩ :=
    F.exists_columnOmissionTrace ν ψ word
  refine ⟨s, q, B, η, hs, hv, hn, hB, hprod, ?_, ?_⟩
  · have hp : orderedPivotValues ν ψ X Fin.revPerm = F.pivotValues ν ψ :=
      reversePivots_upper_word ν ψ hA _
    rw [hp]
    exact htrace
  · change matrixExchangeTensor ν ψ (A * permMatrixUnit K (m + 1) (wordPerm word)) = _
    rw [matrixExchangeTensor_upper_word ν ψ hA word, hcost]

end Counting
