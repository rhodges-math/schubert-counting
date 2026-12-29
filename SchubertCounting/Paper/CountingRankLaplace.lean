import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Sparse Laplace expansion

The row or column of each expansion may be given in advance. Zero entries
never require evaluation of a minor.
-/

namespace Counting.RankExample

open Matrix
open scoped BigOperators

/-- Evaluate a determinant by Laplace expansion, with optional column pivots via transposition. -/
def laplaceDet : (d : ℕ) → List (Bool × ℕ) → Matrix (Fin d) (Fin d) ℤ → ℤ
  | 0, _, _ => 1
  | d + 1, plan, A =>
    let pivot := plan.headD (false, 0)
    let B := if pivot.1 then A.transpose else A
    let i := Fin.ofNat (d + 1) pivot.2
    ∑ j : Fin (d + 1), if B i j = 0 then 0 else
      (-1) ^ (i.val + j.val) * B i j * laplaceDet d plan.tail
        (B.submatrix i.succAbove j.succAbove)

/-- Sparse expansion gives the determinant for every choice of pivot plan. -/
theorem laplaceDet_eq (d : ℕ) (plan : List (Bool × ℕ)) (A : Matrix (Fin d) (Fin d) ℤ) :
    laplaceDet d plan A = A.det := by
  induction d generalizing plan with
  | zero => simp only [laplaceDet, det_fin_zero]
  | succ d ih =>
    let pivot := plan.headD (false, 0)
    let B := if pivot.1 then A.transpose else A
    let i := Fin.ofNat (d + 1) pivot.2
    have hB : B.det = A.det := by
      dsimp only [B]
      split <;> simp
    rw [← hB, det_succ_row B i, laplaceDet]
    apply Finset.sum_congr rfl
    intro j _
    change (if B i j = 0 then 0 else
      (-1) ^ (i.val + j.val) * B i j *
        laplaceDet d plan.tail (B.submatrix i.succAbove j.succAbove)) = _
    rw [ih]
    split_ifs with h <;> simp [h]

end Counting.RankExample
