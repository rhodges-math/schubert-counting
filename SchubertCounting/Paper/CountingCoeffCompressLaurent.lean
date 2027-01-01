module

public import SchubertCounting.Paper.CountingRankLatBasic

/-!
# Coefficients of the inverse of a normalized pencil

For an integral pencil with invertible reduction, its inverse is integral. If the coefficients
of the pencil and the entries of the inverse of its reduction lie in a subring, so do all
coefficients of the inverse. The recurrence solves one coefficient at a time using only that
constant inverse, addition and multiplication.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E : Type*} [DivisionRing E] {m n p : Type*}

/-- Coefficient `j` of each entry of a Laurent matrix. -/
def laurCoeffMat (A : Matrix m n (Laur E)) (j : ℤ) : Matrix m n E :=
  A.map fun x => coeffL x j

/-- Coefficients of a product of integral Laurent matrices satisfy finite noncommutative
convolution. -/
theorem laurCoeffMat_mul [Fintype n] {A : Matrix m n (Laur E)} {B : Matrix n p (Laur E)}
    (hA : IsIntMat A) (hB : IsIntMat B) (j : ℕ) :
    laurCoeffMat (A * B) j =
      ∑ b : Fin (j + 1), laurCoeffMat A ((j : ℤ) - b.val) * laurCoeffMat B b.val := by
  refine Matrix.ext fun i k => ?_
  simp only [laurCoeffMat, Matrix.map_apply, Matrix.mul_apply, coeffL_sum, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc := coeffL_mul_trunc (hA i a) (hB a k) (Fin.last j)
  have hb (b : Fin (j + 1)) : (b : ℕ) ≤ j := Nat.le_of_lt_succ b.isLt
  simpa only [hb, ite_true, Fin.val_last] using hc

variable [Fintype n] [DecidableEq n]

end Counting
