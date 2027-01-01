module

public import SchubertCounting.Paper.CountingFixedJoinReadback
public import SchubertCounting.Paper.CountingRankEvalRank

/-! # The constant coefficient from the simultaneous join -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

section Mask

variable {E α : Type*} [DivisionRing E] [Fintype α] [DecidableEq α] {s : ℕ}

/-- Projection onto one copy of the coefficient space. -/
def copyMask (s : ℕ) (e : α) : Matrix (Fin s × α) (Fin s × α) E :=
  diagonal fun i => if i.2 = e then 1 else 0

/-- Projection on a copy before applying the repeated row selects the same output copy. -/
theorem repeatRow_mul_mask (u : Fin s → E) (e : α) :
    repeatRow u * copyMask s e = Matrix.single e e (1 : E) * repeatRow u := by
  refine Matrix.ext fun i j => ?_
  rw [copyMask, Matrix.mul_diagonal, ← Matrix.diagonal_single, Matrix.diagonal_mul]
  by_cases h : i = j.2
  · rw [h]
    by_cases he : j.2 = e <;> simp [repeatRow, he]
  · simp [repeatRow, h]

end Mask

section Evaluation

variable {K E F α : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype F] [Fintype α] [DecidableEq α] {s : ℕ}

/-- Multiplying the copy matrices by one diagonal unit restricts the evaluated columns. -/
theorem tensMat_mul_mask (C : F → Matrix (Fin s) (Fin s) E) (T : F → Matrix α α K) (e : α) :
    tensMat C T * copyMask s e = tensMat C (fun i => T i * Matrix.single e e (1 : K)) := by
  refine Matrix.ext fun p q => ?_
  rw [copyMask, Matrix.mul_diagonal]
  have hT (i : F) :
      (T i * Matrix.single e e (1 : K)) p.2 q.2 = if q.2 = e then T i p.2 q.2 else 0 := by
    rw [← Matrix.diagonal_single, Matrix.mul_diagonal]
    by_cases h : q.2 = e
    · simp [h]
    · simp [h]
  by_cases h : q.2 = e <;> simp [tensMat, hT, h]

omit [Fintype α] [DecidableEq α] in
private theorem tensMat_add_right (C : F → Matrix (Fin s) (Fin s) E)
    (T B : F → Matrix α α K) :
    tensMat C (fun i => T i + B i) = tensMat C T + tensMat C B := by
  refine Matrix.ext fun p q => ?_
  simp [tensMat, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Upper blocks for the simultaneous join `TᵢP` on the nonconstant letters. -/
def simultaneous (T : F → Matrix α α K) (e : α) : Option F → Matrix α α K
  | none => 0
  | some i => T i * Matrix.single e e 1

variable [DecidableEq F]

/-- The simultaneous direction omits precisely the constant term of the restricted pencil. -/
theorem tensMat_simultaneous (C : Option F → Matrix (Fin s) (Fin s) E)
    (T : F → Matrix α α K) (e : α) :
    tensMat C (simultaneous T e) =
      tensMat C (optLetter T) * copyMask s e - dirMat C (none, e, e) := by
  have h : (fun i => optLetter T i * Matrix.single e e (1 : K)) =
      fun i => simultaneous T e i + individual none e i := by
    funext i
    cases i <;> simp [optLetter, simultaneous, individual]
  rw [tensMat_mul_mask, h, tensMat_add_right, tensMat_individual, add_sub_cancel_right]

/-- The simultaneous upper output is the contracted constant term minus the selected base row. -/
theorem simultaneous_output (C : Option F → Matrix (Fin s) (Fin s) E)
    (T : F → Matrix α α K) (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ)
    (hA : A.val = tensMat C (optLetter T)) (u v : Fin s → E) (e : α) :
    upperOutput A (tensMat C (simultaneous T e)) u v =
      (leftSlice e (repeatRow u * (A⁻¹).val) * C none : Matrix α (Fin s) E) *
        rightSlice e ((A⁻¹).val * repeatCol v) -
          Matrix.single e e (1 : E) * (repeatRow u * (A⁻¹).val * repeatCol v) := by
  let L := repeatRow u * (A⁻¹).val
  let R := (A⁻¹).val * repeatCol v
  have hMask : L * (A.val * copyMask s e) * R =
      Matrix.single e e (1 : E) * (repeatRow u * (A⁻¹).val * repeatCol v) := by
    calc
      _ = (repeatRow u * ((A⁻¹).val * A.val)) * copyMask s e * R := by
        dsimp only [L]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [A.inv_mul, Matrix.mul_one, repeatRow_mul_mask]
        dsimp only [R]
        simp only [Matrix.mul_assoc]
  rw [upperOutput_eq, tensMat_simultaneous, ← hA]
  change -(L * (A.val * copyMask s e - dirMat C (none, e, e)) * R) = _
  rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub, hMask, mul_direction]

end Evaluation

section Readback

variable {E F α : Type*} [DivisionRing E] [Fintype α] [DecidableEq α]

/-- Read the contracted matrices using only the base, individual, and simultaneous outputs. -/
def contractedCoeffs (base : Matrix α α E) (letters : F → Matrix α α E)
    (sim : Matrix α α E) (e : α) : Option F → Matrix α α E
  | none => sim + Matrix.single e e 1 * base
  | some i => -letters i

variable {K : Type*} [Field K] [Algebra K E] [Fintype F] [DecidableEq F] {s : ℕ}

/-- The readback returns every contracted coefficient, including the constant term. -/
theorem contractedCoeffs_eq (C : Option F → Matrix (Fin s) (Fin s) E)
    (T : F → Matrix α α K) (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ)
    (hA : A.val = tensMat C (optLetter T)) (u v : Fin s → E) (e : α) (i : Option F) :
    contractedCoeffs (repeatRow u * (A⁻¹).val * repeatCol v)
        (fun j => upperOutput A (tensMat C (individual (some j) e : _ → Matrix α α K)) u v)
        (upperOutput A (tensMat C (simultaneous T e)) u v) e i =
      (leftSlice e (repeatRow u * (A⁻¹).val) * C i : Matrix α (Fin s) E) *
        rightSlice e ((A⁻¹).val * repeatCol v) := by
  cases i with
  | none => rw [contractedCoeffs, simultaneous_output C T A hA, sub_add_cancel]
  | some i => rw [contractedCoeffs, individual_output, neg_neg]

end Readback

end Counting.FixedJoin
