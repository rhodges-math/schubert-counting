module

public import SchubertCounting.Paper.CountingDigitsReturn
public import SchubertCounting.Paper.CountingRankOrdTrunc

/-! # Solvability and exact readback of the coefficient congruence -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Truncation

variable {D m n p q : Type*} [DivisionRing D]

/-- The first `N` coefficients of each column, listed in the row and degree indices. -/
def truncColumns (N : ℕ) (A : Matrix m q (Laur D)) :
    Matrix (m × Fin N) q D := Matrix.of fun i j => coeffL (A i.1 j) i.2

/-- Multiplication by an integral matrix acts by the truncated convolution matrix. -/
theorem truncColumns_mul {N : ℕ} [Fintype n] {A : Matrix m n (Laur D)}
    {B : Matrix n q (Laur D)} (hA : IsIntMat A) (hB : IsIntMat B) :
    truncColumns N (A * B) = truncMat N A * truncColumns N B := by
  refine Matrix.ext fun i j => ?_
  have hj := truncVec_mulVec (N := N) (y := fun r => B r j) hA (fun r => hB r j)
  simpa only [truncColumns, truncVec, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply] using congrFun hj i

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
/-- Exact left and right factorizations certify both existence of a truncated solution and
independence of its output from the chosen solution. -/
theorem trunc_congruence_spec (N : ℕ)
    {B : Matrix m n (Laur D)} {C : Matrix p n (Laur D)} {D₀ : Matrix m q (Laur D)}
    {Z : Matrix p q (Laur D)} {X : Matrix n q (Laur D)} {Y : Matrix p m (Laur D)}
    (hB : IsIntMat B) (hX : IsIntMat X) (hY : IsIntMat Y)
    (hx : B * X = D₀) (hy : Y * B = C) (hz : Y * D₀ = Z) :
    (∃ X' : Matrix (n × Fin N) q D, truncMat N B * X' = truncColumns N D₀) ∧
      ∀ X' : Matrix (n × Fin N) q D, truncMat N B * X' = truncColumns N D₀ →
        truncMat N C * X' = truncColumns N Z := by
  have hD₀ : IsIntMat D₀ := hx ▸ isIntMat_mul hB hX
  constructor
  · exact ⟨truncColumns N X, by rw [← truncColumns_mul hB hX, hx]⟩
  · intro X' hx'
    rw [← hy, truncMat_mul hY hB, Matrix.mul_assoc, hx', ← truncColumns_mul hY hD₀, hz]

end Truncation

section Scaling

variable {D : Type} [DivisionRing D] {m n p : Type*}

private theorem piScale_mul [Fintype n] (b : ℤ)
    (A : Matrix m n (Laur D)) (B : Matrix n p (Laur D)) :
    piScale b A * B = piScale b (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem mul_piScale [Fintype n] (b : ℤ)
    (A : Matrix m n (Laur D)) (B : Matrix n p (Laur D)) :
    A * piScale b B = piScale b (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← piPow_comm b (A i k), mul_assoc]

private theorem piScale_piScale (a b : ℤ) (A : Matrix m n (Laur D)) :
    piScale a (piScale b A) = piScale (a + b) A := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, ← mul_assoc, piPow_mul]

end Scaling

section Bit

variable {D : Type} [DivisionRing D] {m r c p q : Type*}
  [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

omit [DecidableEq r] in
/-- The finite coefficient congruence returns the scaled updated output for every solution,
given the integral left and right factorizations. -/
theorem bit_congruence_spec (N b : ℕ) (A : (Matrix m m (Laur D))ˣ)
    (F : Matrix r m (Laur D)) (Q : Matrix m c (Laur D))
    (U : Matrix p m (Laur D)) (V : Matrix m q (Laur D))
    (X : Matrix c q (Laur D)) (Y : Matrix p r (Laur D))
    (hX : Q * X = piScale b ((A⁻¹).val * V))
    (hY : Y * F = piScale b (U * (A⁻¹).val))
    (hB : IsIntMat (F * A.val * Q)) (hXi : IsIntMat X) (hYi : IsIntMat Y) :
    (∃ Z : Matrix (c × Fin N) q D,
      truncMat N (F * A.val * Q) * Z = truncColumns N (piScale b (F * V))) ∧
      ∀ Z : Matrix (c × Fin N) q D,
        truncMat N (F * A.val * Q) * Z = truncColumns N (piScale b (F * V)) →
        truncMat N (piScale b (U * Q)) * Z =
          truncColumns N (piScale (2 * (b : ℤ)) (U * (A⁻¹).val * V)) := by
  have hx : F * A.val * Q * X = piScale b (F * V) := by
    rw [Matrix.mul_assoc (F * A.val) Q X, hX, mul_piScale, Matrix.mul_assoc F A.val,
      ← Matrix.mul_assoc A.val (A⁻¹).val V, A.mul_inv, Matrix.one_mul]
  have hy : Y * (F * A.val * Q) = piScale b (U * Q) := by
    rw [← Matrix.mul_assoc Y (F * A.val) Q, ← Matrix.mul_assoc Y F, hY,
      piScale_mul, piScale_mul, Matrix.mul_assoc U (A⁻¹).val, A.inv_mul, Matrix.mul_one]
  have hz : Y * piScale b (F * V) = piScale (2 * (b : ℤ)) (U * (A⁻¹).val * V) := by
    rw [mul_piScale, ← Matrix.mul_assoc, hY, piScale_mul, piScale_piScale, two_mul]
  exact trunc_congruence_spec N hB hXi hYi hx hy hz

end Bit

end Counting.FixedJoin
