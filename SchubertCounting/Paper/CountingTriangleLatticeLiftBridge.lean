module

public import SchubertCounting.Paper.CountingTriangleLatticeClearingPivot
public import SchubertCounting.Paper.CountingSpanPermTranslate

/-! # Exchange tensors agree with the reversing permutation lift -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private theorem rev_letterLeft (i : Fin m) :
    (letterLeft (n := m + 1) i).rev = letterRight (n := m + 1) i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev, letterLeft, letterRight, Fin.val_mk]
  omega

private theorem rev_letterRight (i : Fin m) :
    (letterRight (n := m + 1) i).rev = letterLeft (n := m + 1) i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev, letterLeft, letterRight, Fin.val_mk]
  omega

private theorem rev_mul_adjSwap (i : Fin m) :
    Fin.revPerm * adjSwap (n := m + 1) i = adjSwap (n := m + 1) i.rev * Fin.revPerm := by
  unfold adjSwap
  rw [Equiv.mul_swap_eq_swap_mul]
  change Equiv.swap (letterLeft (n := m + 1) i).rev (letterRight (n := m + 1) i).rev * _ = _
  rw [rev_letterLeft, rev_letterRight, Equiv.swap_comm]

omit [Module ℚ V] in
private theorem value_pair_total (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (z : K) (a : V × V) :
    (valuedPivotReflect ν ψ z a).1 + (valuedPivotReflect ν ψ z a).2 = a.1 + a.2 := by
  classical
  by_cases h : z = 0
  · simp [valuedPivotReflect, h]
  · simp only [valuedPivotReflect, ite_eq_right h, pivotReflect]
    abel

/-- A row edge of the intrinsic pivot tensor is the corresponding swap-lift correction
on the reversed matrix. -/
theorem matrixRowSwap_cost (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) (i : Fin m) :
    let s := adjSwap (n := m + 1) i
    pivotStepCost (matrixPivotValues ν ψ A)
      (matrixPivotValues ν ψ (permMatrixUnit K (m + 1) s * A) ∘ s) =
        rowSwapDelta (n := m + 1) ν ψ (permBlock Fin.revPerm * A.val) i.rev := by
  intro s
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let S := permMatrixUnit K (m + 1) s
  let a := matrixPivotValues ν ψ A
  let b := matrixPivotValues ν ψ (S * A) ∘ s
  let F := Classical.choice (exists_lowerBruhatForm A)
  have hrow := F.row_exchange_pivots ν ψ i
  rw [← matrixPivotValues_eq ν ψ F] at hrow
  change (∀ j, j ≠ l → j ≠ r → b j = a j) ∧
    (b l, b r) = if F.perm.symm l < F.perm.symm r then
      valuedPivotReflect ν ψ (F.lower.val r l) (a l, a r) else (a l, a r) at hrow
  have hsum : b l + b r = a l + a r := by
    have h := congrArg (fun p : V × V => p.1 + p.2) hrow.2
    by_cases ht : F.perm.symm l < F.perm.symm r
    · rw [ite_eq_left ht, value_pair_total] at h
      exact h
    · rw [ite_eq_right ht] at h
      exact h
  let ξ := b r - a l
  let η := b r - a r
  have hbl : b l = a l + a r - b r := by rw [← hsum, add_sub_cancel_right]
  let ex : PivotExchange a b ξ η :=
    ⟨l, r, letterLeft_ne_letterRight (n := m + 1) i, by rw [hbl]; dsimp only [ξ]; abel,
      by dsimp only [ξ]; abel, by rw [hbl]; dsimp only [η]; abel,
      by dsimp only [η]; abel, hrow.1⟩
  have hMat : permBlock (adjSwap (n := m + 1) i.rev) * (permBlock Fin.revPerm * A.val) =
      permBlock Fin.revPerm * (S * A).val := by
    change (permBlock (adjSwap (n := m + 1) i.rev) * (permBlock Fin.revPerm * A.val)) =
      permBlock Fin.revPerm * (permBlock s * A.val)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permBlock_mul, permBlock_mul, rev_mul_adjSwap]
  have hbr : ψ (bottomPivotValue ν (permBlock Fin.revPerm * (S * A).val)
      (letterRight (n := m + 1) i.rev)) = b r := by
    rw [← rev_letterLeft, ← matrixPivotValues_eq_bottomPivot]
    change matrixPivotValues ν ψ (S * A) l = matrixPivotValues ν ψ (S * A) (s r)
    rw [show s r = l from Equiv.swap_apply_right l r]
  have hal : ψ (bottomPivotValue ν (permBlock Fin.revPerm * A.val)
      (letterRight (n := m + 1) i.rev)) = a l := by
    rw [← rev_letterLeft, ← matrixPivotValues_eq_bottomPivot]
  have har : ψ (bottomPivotValue ν (permBlock Fin.revPerm * A.val)
      (letterLeft (n := m + 1) i.rev)) = a r := by
    rw [← rev_letterRight, ← matrixPivotValues_eq_bottomPivot]
  rw [rowSwapDelta_eq, map_sub, map_sub, hMat, hal, har, hbr]
  exact ex.stepCost

/-- The translation part of a permutation lift satisfies the composition rule. -/
theorem rowPermutationDelta_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ τ : Equiv.Perm (Fin (m + 1))) (A : U) :
    rowPermutationDelta ν ψ (σ * τ) A =
      rowPermutationDelta ν ψ τ A +
        rowPermutationDelta ν ψ σ (permMatrixUnit K (m + 1) τ * A) := by
  change (rowPermutationLift ν ψ m (σ * τ) (A, 0)).2 = _
  rw [map_mul, Equiv.Perm.mul_apply, rowPermutationLift_apply ν ψ τ A 0, zero_add,
    rowPermutationLift_apply]

/-- The translation of an adjacent permutation is its swap correction. -/
theorem rowPermutationDelta_adjSwap (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin m) (A : U) :
    rowPermutationDelta ν ψ (adjSwap (n := m + 1) i) A = rowSwapDelta (n := m + 1) ν ψ A.val i := by
  unfold rowPermutationDelta
  rw [rowPermutationLift_adjSwap]
  exact zero_add _

/-- The intrinsic exchange tensor is the reversing lift's translation on the reversed
matrix. This identifies the new column-change proof with the certified target-lift tensor. -/
theorem matrixExchangeTensor_eq_rowPermDelta (ν : AddValuation K (WithTop Γ))
    (ψ : Γ →+ V) (A : U) :
    matrixExchangeTensor ν ψ A =
      rowPermutationDelta ν ψ Fin.revPerm (permMatrixUnit K (m + 1) Fin.revPerm * A) := by
  let P := permMatrixUnit K (m + 1)
  let R := Fin.revPerm (n := m + 1)
  let B := P R * A
  let word := insertionWord R
  let ρ (i : ℕ) : Equiv.Perm (Fin (m + 1)) := wordPerm (word.take i)
  let σ (i : ℕ) := R * (ρ i)⁻¹ * R
  let F (i : ℕ) := rowPermutationDelta ν ψ (σ i) B
  have hRR : R * R = 1 := by
    apply Equiv.ext
    intro i
    exact Fin.rev_rev i
  have hPR : P R * P R = 1 := Units.ext permBlock_rev_mul_self
  have hπ (i) (hi : i < word.length) : ρ (i + 1) = ρ i * adjSwap (n := m + 1) word[i] := by
    change wordPerm (word.take (i + 1)) = wordPerm (word.take i) * _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append]
    simp [wordPerm]
  have hσ (i) (hi : i < word.length) : σ (i + 1) = adjSwap (n := m + 1) word[i].rev * σ i := by
    change R * (ρ (i + 1))⁻¹ * R = _ * (R * (ρ i)⁻¹ * R)
    rw [hπ i hi, _root_.mul_inv_rev, show (adjSwap (n := m + 1) word[i])⁻¹ =
      adjSwap word[i] from rfl,
      ← mul_assoc R (adjSwap (n := m + 1) word[i]) (ρ i)⁻¹, rev_mul_adjSwap]
    simp only [R, mul_assoc]
  have hB (i) : P (σ i) * B = P R * ((P (ρ i))⁻¹ * A) := by
    change P (R * (ρ i)⁻¹ * R) * (P R * A) = _
    rw [map_mul, map_mul, map_inv]
    calc
      _ = P R * (P (ρ i))⁻¹ * (P R * P R) * A := by simp only [mul_assoc]
      _ = _ := by rw [hPR, mul_one, mul_assoc]
  have hstep (i) (hi : i < word.length) :
      pivotStepCost (orderedPivotValues ν ψ A (ρ i))
          (orderedPivotValues ν ψ A (ρ (i + 1))) = F (i + 1) - F i := by
    rw [hπ i hi, orderedPivotValues_mul_adjSwap]
    change pivotStepCost (matrixPivotValues ν ψ ((P (ρ i))⁻¹ * A) ∘ (ρ i).symm)
      ((matrixPivotValues ν ψ (P (adjSwap word[i]) * ((P (ρ i))⁻¹ * A)) ∘
        adjSwap word[i]) ∘ (ρ i).symm) = _
    rw [pivotStepCost_comp, matrixRowSwap_cost]
    change rowSwapDelta (n := m + 1) ν ψ (P R * ((P (ρ i))⁻¹ * A)).val word[i].rev =
      rowPermutationDelta ν ψ (σ (i + 1)) B - rowPermutationDelta ν ψ (σ i) B
    rw [hσ i hi, rowPermutationDelta_mul, hB i, rowPermutationDelta_adjSwap, add_sub_cancel_left]
  have h0 : σ 0 = 1 := by
    change R * (wordPerm (word.take 0))⁻¹ * R = 1
    simpa only [List.take_zero, wordPerm, List.map_nil, List.prod_nil, inv_one, mul_one] using hRR
  have hEnd : ρ word.length = R := by
    change wordPerm (word.take word.length) = R
    rw [List.take_length, wordPerm_insertionWord]
  have hlast : σ word.length = R := by
    change R * (ρ word.length)⁻¹ * R = R
    rw [hEnd, show R⁻¹ = R from rfl, hRR, one_mul]
  change _ = rowPermutationDelta ν ψ R B
  unfold matrixExchangeTensor
  change (∑ i ∈ Finset.range word.length, pivotStepCost (orderedPivotValues ν ψ A (ρ i))
      (orderedPivotValues ν ψ A (ρ (i + 1)))) = _
  calc
    _ = ∑ i ∈ Finset.range word.length, (F (i + 1) - F i) :=
      Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_range_sub]
      change rowPermutationDelta ν ψ (σ word.length) B - rowPermutationDelta ν ψ (σ 0) B = _
      rw [hlast, h0]
      simp [rowPermutationDelta]

end Counting
