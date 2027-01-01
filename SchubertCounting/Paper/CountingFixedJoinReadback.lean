module

public import SchubertCounting.Paper.CountingFixedJoinMatrix
public import Mathlib.Data.Matrix.Basis

/-! # Coefficient contractions from the upper output blocks -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

section Slices

variable {E α p q : Type*} [DivisionRing E] {s : ℕ}

/-- The columns with a specified copy index. -/
def leftSlice (e : α) (L : Matrix p (Fin s × α) E) : Matrix p (Fin s) E :=
  L.submatrix id (fun j => (j, e))

/-- The rows with a specified copy index. -/
def rightSlice (e : α) (R : Matrix (Fin s × α) q E) : Matrix (Fin s) q E :=
  R.submatrix (fun i => (i, e)) id

variable [Fintype α] [DecidableEq α]

/-- The same row acts on each copy of the coefficient space. -/
def repeatRow (u : Fin s → E) : Matrix α (Fin s × α) E :=
  Matrix.of fun a j => if a = j.2 then u j.1 else 0

/-- The same column is inserted into each copy of the coefficient space. -/
def repeatCol (v : Fin s → E) : Matrix (Fin s × α) α E :=
  Matrix.of fun i b => if i.2 = b then v i.1 else 0

/-- Contracting the chosen column slice gives the corresponding output column. -/
theorem leftSlice_mul_col (L : Matrix p (Fin s × α) E) (v : Fin s → E) (e : α) :
    leftSlice e L * replicateCol Unit v =
      (L * repeatCol v).submatrix id (fun _ : Unit => e) := by
  refine Matrix.ext fun i j => ?_
  simp [leftSlice, repeatCol, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    mul_ite]

/-- Contracting the chosen row slice gives the corresponding output row. -/
theorem row_mul_rightSlice (u : Fin s → E) (R : Matrix (Fin s × α) q E) (e : α) :
    replicateRow Unit u * rightSlice e R =
      (repeatRow u * R).submatrix (fun _ : Unit => e) id := by
  refine Matrix.ext fun i j => ?_
  simp [rightSlice, repeatRow, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    ite_mul]

/-- A direction supported on one copy contracts to the two corresponding slices. -/
theorem mul_direction {F : Type*} (C : F → Matrix (Fin s) (Fin s) E)
    (L : Matrix p (Fin s × α) E) (R : Matrix (Fin s × α) q E) (i : F) (e : α) :
    L * dirMat C (i, e, e) * R = leftSlice e L * C i * rightSlice e R := by
  have hLeft (a : p) (j : Fin s) (d : α) :
      (L * dirMat C (i, e, e)) a (j, d) = if d = e then (leftSlice e L * C i) a j else 0 := by
    by_cases h : d = e <;>
      simp [dirMat, leftSlice, Matrix.mul_apply, Matrix.submatrix_apply,
        Fintype.sum_prod_type, h, mul_ite]
  refine Matrix.ext fun a b => ?_
  change (∑ j : Fin s × α, (L * dirMat C (i, e, e)) a j * R j b) =
    ∑ j : Fin s, (leftSlice e L * C i) a j * R (j, e) b
  simp [Fintype.sum_prod_type, hLeft, ite_mul]

end Slices

section Directions

variable {K E F α : Type*} [Field K] [DivisionRing E] [Algebra K E] {s : ℕ}

variable [Fintype F] [DecidableEq F] [DecidableEq α]

/-- Insert a matrix unit in the upper block of just one letter. -/
def individual (i : F) (e : α) : F → Matrix α α K :=
  fun j => if j = i then Matrix.single e e 1 else 0

/-- A single-letter join inserts the coefficient on the chosen copy. -/
theorem tensMat_individual (C : F → Matrix (Fin s) (Fin s) E) (i : F) (e : α) :
    tensMat C (individual (K := K) i e) = dirMat C (i, e, e) := by
  refine Matrix.ext fun p q => ?_
  unfold tensMat
  rw [Finset.sum_eq_single i]
  · have hi : individual (K := K) i e i = Matrix.single e e 1 := ite_eq_left rfl
    rw [hi, Matrix.single_apply]
    change C i p.1 q.1 * algebraMap K E (if e = p.2 ∧ e = q.2 then 1 else 0) =
      if p.2 = e ∧ q.2 = e then C i p.1 q.1 else 0
    by_cases h : p.2 = e ∧ q.2 = e
    · have he : e = p.2 ∧ e = q.2 := ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_left he, ite_eq_left h, map_one, mul_one]
    · have he : ¬ (e = p.2 ∧ e = q.2) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      rw [ite_eq_right he, ite_eq_right h, map_zero, mul_zero]
  · intro j _ hj
    simp [individual, hj]
  · simp

end Directions

section Readback

variable {K E F α : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α] {s : ℕ}

/-- The upper-right output of a joined system with identical endpoints on both copies. -/
def upperOutput (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ)
    (B : Matrix (Fin s × α) (Fin s × α) E) (u v : Fin s → E) :
    Matrix α α E :=
  (fromBlocks (repeatRow u) 0 0 (repeatRow u) * ((upperJoinUnit A B)⁻¹).val *
    fromBlocks (repeatCol v) 0 0 (repeatCol v)).toBlocks₁₂

/-- Evaluating the upper-right output contracts the inserted direction through both inverses. -/
theorem upperOutput_eq (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ)
    (B : Matrix (Fin s × α) (Fin s × α) E) (u v : Fin s → E) :
    upperOutput A B u v =
      -((repeatRow u * (A⁻¹).val * B : Matrix α (Fin s × α) E) *
        ((A⁻¹).val * repeatCol v : Matrix (Fin s × α) α E)) := by
  rw [upperOutput, upper_join_output, toBlocks_fromBlocks₁₂]
  simp only [Matrix.mul_assoc]

/-- Each individual join reads the negative of the corresponding contracted coefficient. -/
theorem individual_output (C : F → Matrix (Fin s) (Fin s) E)
    (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ) (u v : Fin s → E) (i : F) (e : α) :
    upperOutput A (tensMat C (individual (K := K) i e)) u v =
      -((leftSlice e (repeatRow u * (A⁻¹).val) * C i : Matrix α (Fin s) E) *
        rightSlice e ((A⁻¹).val * repeatCol v)) := by
  rw [upperOutput_eq, tensMat_individual, mul_direction]

end Readback

end Counting.FixedJoin
