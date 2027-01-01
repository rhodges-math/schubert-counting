module

public import SchubertCounting.Paper.CountingRankSecondTens
public import Mathlib.Data.Matrix.Block

/-! # Inverses and outputs at constant joins -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

section Ring

variable {R n p q : Type*} [Ring R] [Fintype n] [DecidableEq n]

/-- An upper join of two copies of a full square has an explicit two-sided inverse. -/
def upperJoinUnit (A : (Matrix n n R)ˣ) (B : Matrix n n R) : (Matrix (n ⊕ n) (n ⊕ n) R)ˣ where
  val := fromBlocks A.val B 0 A.val
  inv := fromBlocks (A⁻¹).val (-((A⁻¹).val * B * (A⁻¹).val)) 0 (A⁻¹).val
  val_inv := by
    have h : A.val * ((A⁻¹).val * B * (A⁻¹).val) = B * (A⁻¹).val := by
      rw [← mul_assoc, ← mul_assoc, A.mul_inv, one_mul]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, h]
  inv_val := by
    have h : ((A⁻¹).val * B * (A⁻¹).val) * A.val = (A⁻¹).val * B := by
      rw [mul_assoc ((A⁻¹).val * B), A.inv_mul, mul_one]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, h]

/-- The off-diagonal block of the joined output is the negative contracted direction. -/
theorem upper_join_output (A : (Matrix n n R)ˣ) (B : Matrix n n R)
    (U : Matrix p n R) (V : Matrix n q R) :
    fromBlocks U 0 0 U * ((upperJoinUnit A B)⁻¹).val *
        fromBlocks V 0 0 V =
      fromBlocks (U * (A⁻¹).val * V) (-(U * (A⁻¹).val * B * (A⁻¹).val * V)) 0
        (U * (A⁻¹).val * V) := by
  change fromBlocks U 0 0 U *
      fromBlocks (A⁻¹).val (-((A⁻¹).val * B * (A⁻¹).val)) 0 (A⁻¹).val *
        fromBlocks V 0 0 V = _
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]

end Ring

section Tensor

variable {K E F α : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype F] {s : ℕ}

/-- Evaluation at a block join gives the base evaluation twice and the inserted direction. -/
theorem tensMat_upper_join (C : F → Matrix (Fin s) (Fin s) E)
    (T B : F → Matrix α α K) :
    let e := (Equiv.prodSumDistrib (Fin s) α α).symm
    (tensMat C (fun i => fromBlocks (T i) (B i) 0 (T i))).submatrix e e =
      fromBlocks (tensMat C T) (tensMat C B) 0 (tensMat C T) := by
  dsimp only
  ext x y
  cases x <;> cases y <;>
    simp [tensMat, Matrix.submatrix_apply, Equiv.prodSumDistrib_symm_apply_left,
      Equiv.prodSumDistrib_symm_apply_right]

end Tensor

end Counting.FixedJoin
