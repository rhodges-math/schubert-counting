module

public import SchubertCounting.Paper.CountingChartsSolve
public import SchubertCounting.Paper.CountingPerturbCornerTau
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Determinants of observed blocks

Over `h × h` blocks of a commutative ring, consider a prefix solve of `g` on the block rows `R`
and its observation at block row `o` and normalized column `c`. If the pivot square is invertible,
then

  `det (observed block) · det (pivot square) = det (pivot square with row c replaced by row o)`

(`det_observation_mul`): up to sign, the determinant of the observed block is the ratio of the
prefix determinant obtained by exchanging a single pivot row for the observed row to the original
pivot determinant. Indeed, right multiplication by the inverse pivot square makes the pivot rows
the identity, leaving just the observed block in this determinant. With the exchanged row kept in
the position of the pivot row, no sign occurs. The determinant of a block identity with one
block row replaced is that of its diagonal block (`det_flatBlk_rowUpdate`, by
`det(1 + AB) = det(1 + BA)`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {h : ℕ}

/-- The block identity with block row `c` replaced by `Y`. -/
def rowUpdateOne {l : ℕ} (c : Fin l) (Y : Fin l → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin l) (Fin l) (Matrix (Fin h) (Fin h) R) :=
  Matrix.of fun i j => if i = c then Y j else (1 : Matrix (Fin l) (Fin l) _) i j

/-- **A block identity with one block row replaced** has the determinant of its diagonal
block. -/
theorem det_flatBlk_rowUpdate {l : ℕ} (c : Fin l) (Y : Fin l → Matrix (Fin h) (Fin h) R) :
    (flatBlk (rowUpdateOne c Y)).det = (Y c).det := by
  classical
  let A : Matrix (Fin h × Fin l) (Fin h) R :=
    Matrix.of fun x b => if x.2 = c ∧ x.1 = b then 1 else 0
  let B : Matrix (Fin h) (Fin h × Fin l) R :=
    Matrix.of fun b y => (Y y.2 - if y.2 = c then 1 else 0) b y.1
  have h1 : flatBlk (rowUpdateOne c Y) = 1 + A * B := by
    ext x y
    obtain ⟨a, i⟩ := x
    obtain ⟨d, j⟩ := y
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [flatBlk, rowUpdateOne, Matrix.of_apply, A, B]
    by_cases hi : i = c
    · subst hi
      simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Matrix.sub_apply]
      by_cases hj : j = i
      · subst hj
        simp [Matrix.one_apply, Prod.ext_iff]
      · simp [Prod.ext_iff, hj, Ne.symm hj]
    · simp only [hi, ↓reduceIte, false_and]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Prod.ext_iff]
  have h2 : 1 + B * A = Y c := by
    ext b b'
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [A, B, Matrix.sub_apply, Matrix.one_apply, ite_and]
  rw [h1, det_one_add_mul_comm, h2]

/-- **The determinant of an observed block**: if the pivot square of
the prefix solve is invertible, the observed block times the pivot determinant is the determinant
of the pivot square with the pivot row at `c` exchanged for the observed row. -/
theorem det_observation_mul {n : ℕ} (g : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (O : ObsData n) (hA : IsUnit (prefixSquare g O.l O.hl O.R)) :
    (observation O g).det * (flatBlk (prefixSquare g O.l O.hl O.R)).det =
      (flatBlk (prefixSquare g O.l O.hl (Function.update O.R O.col O.row))).det := by
  classical
  set A := prefixSquare g O.l O.hl O.R
  set Ai := Ring.inverse A
  have hAAi : A * Ai = 1 := Ring.mul_inverse_cancel A hA
  have hAiA : Ai * A = 1 := Ring.inverse_mul_cancel A hA
  set S := prefixSolve g O.l O.hl O.R
  have hS : S = prefixCols g O.l O.hl * Ai := rfl
  have hM : prefixSquare g O.l O.hl (Function.update O.R O.col O.row) =
      rowUpdateOne O.col (fun j => S O.row j) * A := by
    have e : prefixSquare g O.l O.hl (Function.update O.R O.col O.row) * Ai =
        rowUpdateOne O.col (fun j => S O.row j) := by
      ext i j : 1
      simp only [rowUpdateOne, Matrix.of_apply]
      by_cases hi : i = O.col
      · subst hi
        simp only [↓reduceIte, hS, Matrix.mul_apply, prefixSquare, prefixCols,
          Matrix.submatrix_apply, Function.update_self, id]
      · simp only [hi, ↓reduceIte]
        rw [← hAAi]
        simp only [Matrix.mul_apply, prefixSquare, Matrix.submatrix_apply, A,
          Function.update_of_ne hi]
    rw [← e, Matrix.mul_assoc, hAiA, Matrix.mul_one]
  rw [hM, flatBlk_mul, Matrix.det_mul, det_flatBlk_rowUpdate]
  rfl

end Counting
