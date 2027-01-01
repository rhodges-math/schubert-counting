module

public import SchubertCounting.Paper.CountingFPNormRankSys

/-! # Linear systems for affine rectangular matrices

Keep the affine entries in an off-diagonal state block. The identity diagonal makes the square
invertible for every substitution, and the two constant ports extract the affine block.
-/

@[expose] public section

namespace Counting.LeadingCode

open SkewFields Matrix FPNormRank

variable {K : Type} [Field K] {g n k : ℕ}
  (B : Option (Fin g) → Matrix (Fin n) (Fin k) K)

/-- System with a state block for each of the two affine matrix indices. -/
def domainRankBlocks : LinSystem K (Fin g) (Fin n ⊕ Fin k) (Fin k) (Fin n) where
  Q₀ := fromBlocks 1 (-B none) 0 1
  Qℓ := fun l => fromBlocks 0 (if l.2 then -B (some l.1) else 0) 0 0
  B := fromRows 0 1
  C := fromCols 1 0

/-- The affine matrix system with consecutive state indices. -/
def domainRankSys : LinSystem K (Fin g) (Fin (n + k)) (Fin k) (Fin n) :=
  reixSys (domainRankBlocks B) finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _)

variable (a : Fin g → ℤ)

/-- The off-diagonal block of the state square is the negative affine matrix. -/
theorem domainRankBlocks_square :
    (domainRankBlocks B).square a =
      fromBlocks 1 (-evalPencil B (SeriesField.U (k := K) a)) 0 1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · simp [domainRankBlocks, LinSystem.square, affMat, affSeries, Matrix.one_apply]
  · simp [domainRankBlocks, LinSystem.square, affMat, affSeries, evalPencil,
      Fintype.sum_prod_type, costProj_letter, costLetter, SeriesField.U, add_comm]
  · simp [domainRankBlocks, LinSystem.square, affMat, affSeries]
  · simp [domainRankBlocks, LinSystem.square, affMat, affSeries, Matrix.one_apply]

private theorem domainRankBlocks_in :
    (domainRankBlocks B).inMat a = fromRows 0 1 := by
  classical
  ext (i | i) j <;> simp [domainRankBlocks, LinSystem.inMat, Matrix.one_apply]

private theorem domainRankBlocks_out :
    (domainRankBlocks B).outMat a = fromCols 1 0 := by
  classical
  ext i (j | j) <;> simp [domainRankBlocks, LinSystem.outMat, Matrix.one_apply]

/-- Inverting the triangular block square and applying the ports recovers the affine matrix. -/
theorem domainRankBlocks_spec :
    let Q := fromBlocks 1 (evalPencil B (SeriesField.U (k := K) a)) 0 1
    (domainRankBlocks B).square a * Q = 1 ∧ Q * (domainRankBlocks B).square a = 1 ∧
      (domainRankBlocks B).outMat a * Q * (domainRankBlocks B).inMat a =
        evalPencil B (SeriesField.U (k := K) a) := by
  dsimp only
  rw [domainRankBlocks_square, fromBlocks_multiply, fromBlocks_multiply, domainRankBlocks_out,
    domainRankBlocks_in, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [fromBlocks_one]

/-- The consecutive system has the same invertible square and output. -/
theorem domainRankSys_spec :
    ∃ Q : Matrix (Fin (n + k)) (Fin (n + k)) (SeriesField K (Fin g) a),
      (domainRankSys B).square a * Q = 1 ∧ Q * (domainRankSys B).square a = 1 ∧
      (domainRankSys B).outMat a * Q * (domainRankSys B).inMat a =
        evalPencil B (SeriesField.U (k := K) a) := by
  let U : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) (SeriesField K (Fin g) a) :=
    fromBlocks 1 (evalPencil B (SeriesField.U (k := K) a)) 0 1
  let e : Fin (n + k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm
  obtain ⟨hl, hr, ho⟩ := domainRankBlocks_spec B a
  refine ⟨U.submatrix e e, ?_, ?_, ?_⟩
  · rw [domainRankSys, square_reixSys, submatrix_mul_equiv _ _ e e e, hl,
      Matrix.submatrix_one_equiv]
  · rw [domainRankSys, square_reixSys, submatrix_mul_equiv _ _ e e e, hr,
      Matrix.submatrix_one_equiv]
  · rw [domainRankSys, outMat_reixSys, inMat_reixSys, submatrix_mul_equiv, submatrix_mul_equiv]
    rw [show (domainRankBlocks B).outMat a * U * (domainRankBlocks B).inMat a = _ from ho]
    rfl

end Counting.LeadingCode
