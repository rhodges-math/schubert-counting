module

public import SchubertCounting.Paper.CountingFullDifferentialLogCovariance
public import SchubertCounting.Paper.CountingFullDifferentialAdvancingTensor

/-! # The target tensor on the row-reversal pivots -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- An adjacent row exchange in any prescribed row order changes only the labelled
pivots of the two exchanged rows and preserves their sum. -/
theorem orderedLogPivots_step_pair (D : Derivation k K V) (A : U)
    (ρ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    let l := ρ (letterLeft (n := m + 1) i)
    let r := ρ (letterRight (n := m + 1) i)
    let a := orderedLogPivots D A ρ
    let b := orderedLogPivots D A (ρ * adjSwap (n := m + 1) i)
    (∀ j, j ≠ l → j ≠ r → b j = a j) ∧ b l + b r = a l + a r := by
  intro l r a b
  let B := (permMatrixUnit K (m + 1) ρ)⁻¹ * A
  let L := letterLeft (n := m + 1) i
  let R := letterRight (n := m + 1) i
  let s := adjSwap (n := m + 1) i
  let S := permMatrixUnit K (m + 1) s
  obtain ⟨F⟩ := exists_lowerBruhatForm B
  have ha (j) : a (ρ j) = F.logPivots D j := by
    change matrixLogPivots D B (ρ.symm (ρ j)) = _
    rw [Equiv.symm_apply_apply, matrixLogPivots_eq D F]
  have hb (j) : b (ρ j) = matrixLogPivots D (S * B) (s j) := by
    change orderedLogPivots D A (ρ * s) (ρ j) = _
    rw [orderedLogPivots_mul_adjSwap]
    change matrixLogPivots D (S * B) (s (ρ.symm (ρ j))) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨hFix, hPair⟩ := F.log_row_exchange D i
  refine ⟨?_, ?_⟩
  · intro j hjl hjr
    obtain ⟨j, rfl⟩ := ρ.surjective j
    rw [ha, hb]
    exact hFix j (fun he => hjl (congrArg ρ he)) (fun he => hjr (congrArg ρ he))
  · change b (ρ L) + b (ρ R) = a (ρ L) + a (ρ R)
    simp only [ha, hb]
    have hsum := congrArg (fun p : V × V => p.1 + p.2) hPair
    by_cases hlt : F.perm.symm L < F.perm.symm R
    · rw [ite_eq_left hlt] at hsum
      exact hsum.trans (logPivotReflect_sum D _ _)
    · rw [ite_eq_right hlt] at hsum
      exact hsum

/-- The advancing pivot, read in its original row label after a step
of the reversing word. -/
noncomputable def targetAdvancingLogPivot (D : Derivation k K V) (A : U) :
    Fin (insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))).length → V :=
  let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  fun i =>
    orderedLogPivots D A (wordPerm (word.take (i.val + 1)))
      (wordPerm (word.take i.val) (letterRight (n := m + 1) word[i.val]))

/-- The logarithmic target tensor has unit determinant in the original diagonal
and all the advancing pivots, in row-exchange order. -/
theorem exists_target_advancing_log_tensor (D : Derivation k K V) (A : U)
    (hl : ∀ i j, i < j → A.val i j = 0) (hd : ∀ i, A.val i i ≠ 0) :
    let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
    let s := m + 1 + word.length
    let δ := matrixDiagonalLogPivots D A
    let p := Fin.append δ (targetAdvancingLogPivot D A)
    ∃ C : Matrix (Fin s) (Fin s) ℤ, C.det = 1 ∧
      matrixLogExchangeTensor D A + logPivotPairing δ δ = logTensorMatrix (R := K) p C := by
  intro word s δ p
  let ρ (i : ℕ) := wordPerm (word.take i)
  let state (i : ℕ) := orderedLogPivots D A (ρ i)
  let L (i : Fin word.length) := ρ i.val (letterLeft (n := m + 1) word[i.val])
  let R (i : Fin word.length) := ρ i.val (letterRight (n := m + 1) word[i.val])
  let z := targetAdvancingLogPivot D A
  have hFirst : state 0 = δ := by
    let F : LowerBruhatForm (1 : U) :=
      ⟨1, 1, 1, isLowerUni_one, inUpperBorel_one, by simp⟩
    have hOne : matrixLogPivots D (1 : U) = 0 := by
      rw [matrixLogPivots_eq D F]
      funext i
      simp [LowerBruhatForm.logPivots, F]
    change orderedLogPivots D A 1 = _
    rw [orderedLogPivots_one]
    simpa only [mul_one, hOne, zero_add] using matrixLogPivots_mul_lower D (A := (1 : U)) hl hd
  have hStep (i : Fin word.length) : ρ (i.val + 1) = ρ i.val *
      adjSwap (n := m + 1) word[i.val] := by
    change wordPerm (word.take (i.val + 1)) = wordPerm (word.take i.val) * _
    rw [List.take_succ_eq_append_getElem i.isLt, wordPerm_append, wordPerm_singleton]
  have hPair (i : Fin word.length) :
      (∀ j, j ≠ L i → j ≠ R i → state (i.val + 1) j = state i.val j) ∧
        state (i.val + 1) (L i) + state (i.val + 1) (R i) =
          state i.val (L i) + state i.val (R i) := by
    simpa only [state, hStep] using orderedLogPivots_step_pair D A (ρ i.val) word[i.val]
  obtain ⟨C, hC, hT⟩ := exists_logTensorMatrix_advancing (R := K) δ state L R z
    hFirst (fun i => (ρ i.val).injective.ne (letterLeft_ne_letterRight (n := m + 1) word[i.val]))
    (fun i => (hPair i).1) (fun i => (hPair i).2) (fun _ => rfl)
  refine ⟨C, hC, ?_⟩
  rw [add_comm]
  change logPivotPairing δ δ + (∑ j ∈ Finset.range word.length,
    logStepCost (state j) (state (j + 1))) = logTensorMatrix p C
  rw [← Fin.sum_univ_eq_sum_range]
  exact hT

end Counting
