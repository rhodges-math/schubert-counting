module

public import SchubertCounting.Paper.CountingFixedJoinConstant

/-! # The upper-block scalar output at a joined substitution -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {K E ι α : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype ι] [Fintype α] [DecidableEq α] {s : ℕ}

/-- Place the explicit upper-join unit in the state-by-copy index order. -/
def evaluationJoinUnit
    (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ) (B : Matrix (Fin s × α) (Fin s × α) E) :
    (Matrix (Fin s × (α ⊕ α)) (Fin s × (α ⊕ α)) E)ˣ :=
  let e := (Equiv.prodSumDistrib (Fin s) α α).symm
  (upperJoinUnit A B).map (Matrix.reindexRingEquiv E e).toMonoidHom

/-- The reordered join is the evaluated affine pencil at the joined tuple. -/
theorem evaluationJoinUnit_val
    (C : ι → Matrix (Fin s) (Fin s) E) (T B : ι → Matrix α α K)
    (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ) (hA : A.val = tensMat C T) :
    (evaluationJoinUnit A (tensMat C B)).val =
      tensMat C (fun i => fromBlocks (T i) (B i) 0 (T i)) := by
  let e := (Equiv.prodSumDistrib (Fin s) α α).symm
  have h := tensMat_upper_join C T B
  change (tensMat C (fun i => fromBlocks (T i) (B i) 0 (T i))).submatrix e e =
    fromBlocks (tensMat C T) (tensMat C B) 0 (tensMat C T) at h
  rw [← hA] at h
  refine Matrix.ext fun i j => ?_
  have he := congrArg
    (fun G : Matrix ((Fin s × α) ⊕ (Fin s × α)) ((Fin s × α) ⊕ (Fin s × α)) E =>
      G (e.symm i) (e.symm j)) h
  change (fromBlocks A.val (tensMat C B) 0 A.val) (e.symm i) (e.symm j) = _
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using he.symm

/-- The upper-right block of the joined output in state-by-copy order is the readback used
in the stored table. -/
theorem evaluationJoinUnit_upper
    (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ) (B : Matrix (Fin s × α) (Fin s × α) E)
    (u v : Fin s → E) :
    (repeatRow u * ((evaluationJoinUnit A B)⁻¹).val * repeatCol v).toBlocks₁₂ =
      upperOutput A B u v := by
  let e := (Equiv.prodSumDistrib (Fin s) α α).symm
  have hinv : ((evaluationJoinUnit A B)⁻¹).val.submatrix e e = ((upperJoinUnit A B)⁻¹).val := by
    refine Matrix.ext fun i j => ?_
    change ((upperJoinUnit A B)⁻¹).val (e.symm (e i)) (e.symm (e j)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hu : (repeatRow (α := α ⊕ α) u).submatrix id e =
      fromBlocks (repeatRow u) 0 0 (repeatRow u) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    all_goals
      simp [repeatRow, e, Matrix.submatrix_apply, Equiv.prodSumDistrib_symm_apply_left,
        Equiv.prodSumDistrib_symm_apply_right]
  have hv : (repeatCol (α := α ⊕ α) v).submatrix e id =
      fromBlocks (repeatCol v) 0 0 (repeatCol v) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    all_goals
      simp [repeatCol, e, Matrix.submatrix_apply, Equiv.prodSumDistrib_symm_apply_left,
        Equiv.prodSumDistrib_symm_apply_right]
  unfold upperOutput
  rw [← hu, ← hv, ← hinv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

end Counting.FixedJoin
