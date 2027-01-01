module

public import SchubertCounting.Paper.CountingCoeffCompressLaurent
public import SchubertCounting.Paper.CountingLetterRankTensorLaurent

/-!
# Affine systems for coefficients by finite truncation

A finite truncation of an affine Laurent pencil is again affine in the last-group letters.
Truncation commutes with both generic and tensor evaluation. The coefficients of a Laurent
output with integral ends are therefore entries of the associated truncated output.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S ι : Type*} [DivisionRing E] [DivisionRing S] {m n p : Type*} {N h : ℕ}

section Generic

variable [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

/-- Truncating the Laurent pencil gives the affine pencil of the truncated coefficient
matrices. -/
theorem truncMat_letterPencilLaur (C : Option ι → Matrix m n (Laur E)) :
    truncMat N (letterPencilLaur C) =
      evalDivisionPencil MNSeries.C (fun i => truncMat N (C i)) magnusLetter := by
  refine Matrix.ext fun ⟨r, a⟩ ⟨c, b⟩ => ?_
  by_cases hb : (b : ℕ) ≤ a <;>
    simp [truncMat, letterPencilLaur, evalDivisionPencil, hb, coeffL_add, coeffL_sum,
      coeffL_mapL, coeffL_mul_C]

end Generic

/-- Swap the tensor copy and the truncation index. -/
def tensorTruncEquiv (m : Type*) (N h : ℕ) : (m × Fin N) × Fin h ≃ (m × Fin h) × Fin N where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor evaluation commutes with finite Laurent truncation. -/
theorem divisionPencilTensor_truncMat {F : Type*} [Fintype F] (φ : E →+* S)
    (C : F → Matrix m n (Laur E)) (Y : F → Matrix (Fin h) (Fin h) S) :
    divisionPencilTensor φ (fun f => truncMat N (C f)) Y =
      (truncMat N (letterTensorLaur φ C Y)).submatrix
        (tensorTruncEquiv m N h) (tensorTruncEquiv n N h) := by
  refine Matrix.ext fun ⟨⟨r, a⟩, i⟩ ⟨⟨c, b⟩, k⟩ => ?_
  by_cases hb : (b : ℕ) ≤ a <;>
    simp [divisionPencilTensor, truncMat, letterTensorLaur, tensorTruncEquiv, hb, coeffL_sum,
      coeffL_mul_C, coeffL_mapL]

/-- The truncated input reads a constant input at degree zero. -/
def truncRhs (hN : 0 < N) (V : Matrix n p (Laur E)) : Matrix (n × Fin N) p E :=
  (truncMat N V).submatrix id (fun k => (k, ⟨0, hN⟩))

/-- The truncated output reads rows of the prescribed degree. -/
def truncOutput (j : Fin N) (U : Matrix m n (Laur E)) : Matrix m (n × Fin N) E :=
  (truncMat N U).submatrix (fun i => (i, j)) id

/-- The coefficient of an integral output is the output of the truncated system. -/
theorem laurCoeffMat_eq_trunc_output [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {U : Matrix m n (Laur E)} {B : Matrix n n (Laur E)} {V : Matrix n p (Laur E)}
    (hU : IsIntMat U) (hB : IsIntMat B) (hV : IsIntMat V) (j : Fin N) :
    laurCoeffMat (U * B * V) j.val =
      truncOutput j U * truncMat N B * truncRhs (lt_of_le_of_lt (Nat.zero_le _) j.isLt) V := by
  change laurCoeffMat (U * B * V) j.val =
    (truncMat N U * truncMat N B * truncMat N V).submatrix (fun i => (i, j))
      (fun k => (k, ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩))
  rw [← truncMat_mul hU hB, ← truncMat_mul (isIntMat_mul hU hB) hV]
  refine Matrix.ext fun _ _ => ?_
  simp [truncMat, laurCoeffMat]

end Counting
