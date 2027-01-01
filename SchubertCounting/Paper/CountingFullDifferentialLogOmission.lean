module

public import SchubertCounting.Paper.CountingFullDifferentialLogCovariance
public import SchubertCounting.Paper.CountingFullDifferentialLogTrace
public import SchubertCounting.Paper.CountingTriangleLatticeChart

/-! # The exchange tensor from a flag's omission increments -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private theorem reversePivots_upper_word (D : Derivation k K V)
    {A : U} (hA : InUpperBorel A.val) (σ : Equiv.Perm (Fin (m + 1))) :
    orderedLogPivots D (A * permMatrixUnit K (m + 1) σ) Fin.revPerm =
      matrixDiagonalLogPivots D A := by
  rw [orderedLogPivots_reverse_mul_upper D hA]
  have h := orderedLogPivots_perm_upper D σ Fin.revPerm
    (B := (1 : U)) (inUpperBorel_one (n := m + 1) (Q := K))
  have h1 : matrixDiagonalLogPivots D (1 : U) = 0 := by
    funext i
    simp [matrixDiagonalLogPivots]
  rw [mul_one, h1] at h
  rw [h]
  change (0 : Fin (m + 1) → V) + matrixDiagonalLogPivots D A = _
  exact zero_add _

/-- For an upper initial matrix the reverse-order pivots stay fixed along the changed
columns, leaving just the negative lower-pivot contributions. -/
theorem matrixLogExchangeTensor_upper_word (D : Derivation k K V)
    {A : U} (hA : InUpperBorel A.val) (word : List (Fin m)) :
    matrixLogExchangeTensor D (A * permMatrixUnit K (m + 1) (wordPerm word)) =
      -columnLowerLogCost D A word := by
  let C := columnPrefixMatrix A word
  let F := fun i => matrixLogExchangeTensor D (C i)
  let d := fun i => matrixLogPivots D (C i)
  have h0 : C 0 = A := by simp [C, columnPrefixMatrix, wordPerm]
  have hf₀ : F 0 = 0 := by
    change matrixLogExchangeTensor D (C 0) = 0
    rw [h0]
    simpa using matrixLogExchangeTensor_perm_upper D 1 hA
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
  have hp (i) : orderedLogPivots D (C i) Fin.revPerm = matrixDiagonalLogPivots D A :=
    reversePivots_upper_word D hA _
  have hd (i) (hi : i < word.length) : F (i + 1) - F i =
      -logStepCost (R := K) (d i) (d (i + 1)) := by
    have ht := matrix_log_column_change D (C i) word[i]
    change matrixLogExchangeTensor D (C i * permMatrixUnit K (m + 1) (adjSwap word[i])) -
      matrixLogExchangeTensor D (C i) = _
      at ht
    rw [← hstep i hi, hp i, hp (i + 1)] at ht
    simpa [F, d] using ht
  rw [← hEnd]
  change F word.length = _
  calc
    _ = F word.length - F 0 := by rw [hf₀, sub_zero]
    _ = ∑ i ∈ Finset.range word.length, (F (i + 1) - F i) :=
      (Finset.sum_range_sub F word.length).symm
    _ = _ := by
      rw [columnLowerLogCost, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.mp hi)

/-- A distinguished product obtained from an upper representative comes with the
omission trace from reverse to identity pivot order. Its exchange tensor is the negative
sum of the paired omission increments. -/
theorem exists_log_omission_tensor (D : Derivation k K V)
    {A : U} (hA : InUpperBorel A.val) (word : List (Fin m)) :
    let X := A * permMatrixUnit K (m + 1) (wordPerm word)
    ∃ (s : List DeodharStep) (q : ℕ → K) (B : U) (η : List V),
      s.length = word.length ∧ DeodharValid (1 : Equiv.Perm (Fin (m + 1))) word s ∧
      DeodharStayNonzero s q ∧ InUpperBorel B.val ∧
      X.val = deodharProd (n := m + 1) word s q * B.val ∧
      PivotTrace (orderedLogPivots D X Fin.revPerm) (matrixLogPivots D X)
        (chartOmissionLogs D s q) η ∧ matrixLogExchangeTensor D X =
          -(List.zipWith (fun u v => u ⊗ₜ[K] v) (chartOmissionLogs D s q) η).sum := by
  intro X
  let F : LowerBruhatForm (m := m) (K := K) A :=
    ⟨1, 1, A, isLowerUni_one, hA, by simp⟩
  obtain ⟨s, q, B, η, hs, hv, hn, hB, hprod, htrace, hcost⟩ :=
    F.exists_columnLogOmissionTrace D word
  refine ⟨s, q, B, η, hs, hv, hn, hB, hprod, ?_, ?_⟩
  · have hp : orderedLogPivots D X Fin.revPerm = F.logPivots D :=
      reversePivots_upper_word D hA _
    rw [hp]
    exact htrace
  · change matrixLogExchangeTensor D (A * permMatrixUnit K (m + 1) (wordPerm word)) = _
    rw [matrixLogExchangeTensor_upper_word D hA word, hcost]

/-- For any representative of a given distinguished flag, the intrinsic exchange tensor
is the negative pairing of that chart's two increment lists. -/
theorem DeodharPath.exists_log_omission_tensor_of_repr (D : Derivation k K V)
    {τ γ : Equiv.Perm (Fin (m + 1))} (p : DeodharPath K τ γ) {X C : U}
    (hC : InUpperBorel C.val) (hX : X.val = p.repr * C.val) :
    ∃ η, PivotTrace (orderedLogPivots D X Fin.revPerm) (matrixLogPivots D X)
      (chartOmissionLogs D p.steps p.coeff) η ∧ matrixLogExchangeTensor D X =
        -(List.zipWith (fun u v => u ⊗ₜ[K] v) (chartOmissionLogs D p.steps p.coeff) η).sum := by
  have hUp : InUpperOrbit τ X.val := hX.symm ▸ (p.inRichardson.1.mul_upper hC)
  obtain ⟨A, N, hA, hN, hx⟩ := upperOrbit_unitriangular_tail hUp
  let Y := A * permMatrixUnit K (m + 1) τ
  have hy : X = Y * N := hx
  obtain ⟨s, q, B, η, hs, hv, hn, hB, hprod, htrace, hT⟩ :=
    exists_log_omission_tensor D hA (insertionWord τ)
  rw [wordPerm_insertionWord] at hprod htrace hT
  change Y.val = _ at hprod
  let E := B * N * C⁻¹
  have hE : InUpperBorel E.val := (hB.mul hN.inUpperBorel).mul hC.unit_inv_mem
  have he : deodharProd (insertionWord τ) s q * E.val = p.repr := calc
    _ = (Y * N).val * C.inv := by
      change deodharProd (insertionWord τ) s q * (B.val * N.val * C.inv) =
        (Y.val * N.val) * C.inv
      rw [hprod]
      simp only [Matrix.mul_assoc]
    _ = X.val * C.inv := by rw [← hy]
    _ = _ := by rw [hX, Matrix.mul_assoc, C.val_inv, Matrix.mul_one]
  obtain ⟨heq, hq⟩ := deodharProd_path_unique (insertionWord τ)
    (leftAscents_of_isReduced (isReduced_insertionWord τ)) 1
    hs p.steps_length hv p.valid hn p.staysNe hE he
  have hvals : chartOmissionLogs D s q = chartOmissionLogs D p.steps p.coeff := by
    unfold chartOmissionLogs
    congr 1
    rw [← heq]
    exact omissionCoeffs_congr_of_count s q p.coeff hq
  rw [hvals] at htrace hT
  refine ⟨η, ?_, ?_⟩
  · rw [hy, matrixLogPivots_mul_upperUni D hN]
    have hv : orderedLogPivots D (Y * N) Fin.revPerm =
        orderedLogPivots D Y Fin.revPerm := by
      unfold orderedLogPivots
      rw [← mul_assoc, matrixLogPivots_mul_upperUni D hN]
    rw [hv]
    exact htrace
  · rw [hy, matrixLogExchangeTensor_mul_upperUni D hN]
    exact hT

end Counting
