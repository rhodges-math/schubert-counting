module

public import SchubertCounting.Paper.CountingJoinCongruenceCopies
public import SchubertCounting.Paper.CountingDetOrderBlocks
public import SchubertCounting.Paper.CountingRankDigitBorder

/-! # The bit congruence in terms of the stored tables -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

section Ends

variable {E β : Type*} [DivisionRing E] [Fintype β] [DecidableEq β] {s h : ℕ}

/-- Repeating the row contraction produces the repeated row of the stored base value. -/
theorem repeatRow_mul_copyDiag (Q : Matrix (Fin s) (Fin h) E) (u : Fin s → E) :
    repeatRow (α := β) u * copyDiag Q =
      repeatRow (fun j => (replicateRow Unit u * Q) () j) := by
  refine Matrix.ext fun a ⟨j, b⟩ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ i : Fin s, ∑ c : β, (if a = c then u i else 0) *
    (if c = b then Q i j else 0)) = _
  simp only [ite_mul, zero_mul, mul_ite]
  simp [repeatRow, Matrix.mul_apply]

/-- Repeating the column contraction produces the repeated column of the stored base value. -/
theorem copyDiag_mul_repeatCol (F : Matrix (Fin h) (Fin s) E) (v : Fin s → E) :
    copyDiag F * repeatCol (α := β) v =
      repeatCol (fun i => (F * replicateCol Unit v) i ()) := by
  refine Matrix.ext fun ⟨i, a⟩ b => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ j : Fin s, ∑ c : β, (if a = c then F i j else 0) *
    (if c = b then v j else 0)) = _
  simp only [ite_mul, zero_mul, mul_ite]
  simp [repeatCol, Matrix.mul_apply]

end Ends

section Tables

variable {D : Type} {K ι β : Type*}
  [DivisionRing D] [Field K] [Algebra K (Laur D)] [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {s h : ℕ}

/-- The contraction in the coefficient congruence can be read from just the three kinds of
stored output. At an arbitrary target point the comparison on the two families of
functionals suffices for existence and solution-independent readback. -/
theorem bit_congruence_from_tables (N b : ℕ) (bit : Option ι → Bool)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (T : ι → Matrix (Fin h) (Fin h) K) (X : ι → Matrix β β K)
    (J : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))ˣ)
    (A : (Matrix (Fin s × β) (Fin s × β) (Laur D))ˣ)
    (hJ : J.val = tensMat C (optLetter T))
    (hA : A.val = tensMat (fun k => piScale ((bit k).toNat) (C k)) (optLetter X))
    (u v : Fin s → Laur D) (e : Fin h)
    (hColumn : ∀ a : β, columnOrderDominates (rightSlice e ((J⁻¹).val * repeatCol v))
      ((piScale b ((A⁻¹).val * repeatCol v)).submatrix (fun i => (i, a)) id))
    (hRow : ∀ a : β, rowOrderDominates (leftSlice e (repeatRow u * (J⁻¹).val))
      ((piScale b (repeatRow u * (A⁻¹).val)).submatrix id (fun i => (i, a))))
    (hX : ∀ k a b, IsIntL (algebraMap K (Laur D) (optLetter X k a b)))
    (hBase : IsIntMat (repeatRow u * (J⁻¹).val * repeatCol v))
    (hLetters : ∀ j,
      IsIntMat
          (upperOutput J (tensMat C (individual (some j) e : _ → Matrix (Fin h) (Fin h) K)) u v))
    (hSim : IsIntMat (upperOutput J (tensMat C (simultaneous T e)) u v)) :
    let base := repeatRow u * (J⁻¹).val * repeatCol v
    let readCoeffs := contractedCoeffs base
      (fun j => upperOutput J
          (tensMat C (individual (some j) e : _ → Matrix (Fin h) (Fin h) K)) u v)
      (upperOutput J (tensMat C (simultaneous T e)) u v) e
    let L := rectTensor (fun k => piScale ((bit k).toNat) (readCoeffs k)) (optLetter X)
    let V := piScale b (repeatCol fun i => base i e)
    let U := piScale b (repeatRow fun j => base e j)
    (∃ W : Matrix ((Fin h × β) × Fin N) β D, truncMat N L * W = truncColumns N V) ∧
      ∀ W : Matrix ((Fin h × β) × Fin N) β D, truncMat N L * W = truncColumns N V →
        truncMat N U * W =
          truncColumns N (piScale (2 * (b : ℤ)) (repeatRow u * (A⁻¹).val * repeatCol v)) := by
  let F : Matrix (Fin h) (Fin s) (Laur D) := leftSlice e (repeatRow u * (J⁻¹).val)
  let Q : Matrix (Fin s) (Fin h) (Laur D) := rightSlice e ((J⁻¹).val * repeatCol v)
  let base := repeatRow u * (J⁻¹).val * repeatCol v
  let readCoeffs := contractedCoeffs base
    (fun j => upperOutput J (tensMat C (individual (some j) e : _ → Matrix (Fin h) (Fin h) K)) u v)
    (upperOutput J (tensMat C (simultaneous T e)) u v) e
  let L := rectTensor (fun k => piScale ((bit k).toNat) (readCoeffs k)) (optLetter X)
  have read_eq (k : Option ι) : readCoeffs k = F * C k * Q :=
    contractedCoeffs_eq C T J hJ u v e k
  have hL : copyDiag F * A.val * copyDiag Q = L := by
    rw [hA]
    change copyDiag F * rectTensor (fun k => piScale ((bit k).toNat) (C k)) (optLetter X) *
      copyDiag Q = L
    rw [copyDiag_bit_contract]
    change _ = rectTensor (fun k => piScale ((bit k).toNat) (readCoeffs k)) (optLetter X)
    simp only [read_eq]
  have hV : copyDiag F * repeatCol (α := β) v = repeatCol (fun i => base i e) := by
    rw [copyDiag_mul_repeatCol]
    change repeatCol (fun i => (F * replicateCol Unit v) i ()) = _
    rw [leftSlice_mul_col]
    rfl
  have hU : repeatRow (α := β) u * copyDiag Q = repeatRow (fun j => base e j) := by
    rw [repeatRow_mul_copyDiag]
    change repeatRow (fun j => (replicateRow Unit u * Q) () j) = _
    rw [row_mul_rightSlice, ← Matrix.mul_assoc]
    rfl
  have hInt : IsIntMat (copyDiag F * A.val * copyDiag Q) := by
    rw [hL]
    exact rectTensor_bit_integral bit readCoeffs _
        (contractedCoeffs_integral _ _ _ _ hBase hLetters hSim) hX
  have hSolve := copy_bit_congruence_spec N b A F Q (repeatRow u) (repeatCol v) hColumn hRow hInt
  rw [hL, hV, hU] at hSolve
  exact hSolve

end Tables

section Order

variable {D n : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]

end Order

end Counting.FixedJoin
