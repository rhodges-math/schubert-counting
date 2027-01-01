module

public import SchubertCounting.Paper.CountingJoinCongruenceMatrixCode

/-! # The exact coded congruence algorithm on finite matrices -/

@[expose] public section

namespace Counting.FixedJoin

open CanonFP FPLinearAlgebra Matrix

variable (F : FieldCode)
variable {z : List Bool} {m n p k : ℕ}

private theorem congruenceSolutionS_columns (A : Matrix (Fin m) (Fin n) (F.K z))
    (B : Matrix (Fin m) (Fin k) (F.K z)) (j : Fin k) :
    congruenceSolutionS F z (F.matEnc z (padRect A) m n) (F.matEnc z (padRect B) m k) m n k j.val =
      F.vecEnc z (fun i => padRect (congruenceColumns A B) i j.val) n := by
  unfold congruenceSolutionS
  rw [congruenceColumnS_enc (padRect B) j.isLt, FieldCode.solveS_enc]
  change F.vecEnc z
      (solveVec (gjRun m (n + 1) (augMat (padRect A) (fun i => padRect B i j.val) n)) n
        (rowStart (gjRun m (n + 1) (augMat (padRect A) (fun i => padRect B i j.val) n)) m
          (n + 1))) n = _
  unfold FieldCode.vecEnc
  refine List.flatMap_congr fun i hi => ?_
  simp only [padRect, List.mem_range.mp hi, j.isLt, and_self, dite_true, congruenceColumns,
    Matrix.of_apply]

/-- The coded readback implements the same column algorithm, with the same choices
of free coordinates, as the typed readback. -/
theorem congruenceReadS_fin_exact (A : Matrix (Fin m) (Fin n) (F.K z))
    (B : Matrix (Fin m) (Fin k) (F.K z)) (C : Matrix (Fin p) (Fin n) (F.K z)) :
    congruenceReadS F z (F.matEnc z (padRect A) m n) (F.matEnc z (padRect B) m k)
      (F.matEnc z (padRect C) p n) m n p k =
          F.matEnc z (padRect (congruenceReadFin A B C)) p k := by
  unfold congruenceReadS congruenceReadFin
  conv_rhs => unfold FieldCode.matEnc
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht'
  let i : Fin p := ⟨t / k, (Nat.div_lt_iff_lt_mul hk).mpr ht'⟩
  let j : Fin k := ⟨t % k, Nat.mod_lt t hk⟩
  change F.sumC z (fun l => F.mul z (F.ent z (F.matEnc z (padRect C) p n) n i.val l)
    (F.blk z (congruenceSolutionS F z (F.matEnc z (padRect A) m n)
      (F.matEnc z (padRect B) m k) m n k j.val) l)) n =
      F.enc z (padRect (C * congruenceColumns A B) i.val j.val)
  rw [congruenceSolutionS_columns F A B j]
  rw [F.sumC_enc z (h := fun l => padRect C i.val l * padRect (congruenceColumns A B) l j.val)
    (fun l hl => by rw [FieldCode.ent_matEnc i.isLt hl, F.blk_vecEnc _ hl, F.mul_enc])]
  rw [← Fin.sum_univ_eq_sum_range]
  apply congrArg (F.enc z)
  simp [padRect, i.isLt, j.isLt, Matrix.mul_apply]

/-- The exact coded readback also holds with named indices and their enumerations. -/
theorem congruenceReadS_matrix_exact {M N P K : Type*}
    (em : Fin m ≃ M) (en : Fin n ≃ N) (ep : Fin p ≃ P) (ek : Fin k ≃ K)
    (A : Matrix M N (F.K z)) (B : Matrix M K (F.K z)) (C : Matrix P N (F.K z)) :
    congruenceReadS F z (congruenceMatrixCode em en A) (congruenceMatrixCode em ek B)
      (congruenceMatrixCode ep en C) m n p k =
      congruenceMatrixCode ep ek (congruenceReadMatrix em en ep ek A B C) := by
  unfold congruenceMatrixCode congruenceReadMatrix
  rw [congruenceReadS_fin_exact F]
  refine F.matEnc_congr z fun i hi j hj => ?_
  simp only [padRect, hi, hj, and_self, dite_true, Matrix.submatrix_apply, Equiv.symm_apply_apply]

end Counting.FixedJoin