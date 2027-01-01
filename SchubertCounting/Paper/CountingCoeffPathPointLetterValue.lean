module

public import SchubertCounting.Paper.CountingCoeffPathPointLetterSpec
public import SchubertCounting.Paper.CountingCoeffPathPointInverseValue

/-!
# Values of the affine path factors

The unitriangular coefficient system evaluates to the requested pencil
coefficient. At the terminal index its output is the identity matrix.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra FPNormRank LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w

/-- The first-group value of the numbered coefficient. -/
noncomputable def coeffPointLetterValue (f : ℕ) : Matrix (Fin s) (Fin s) E :=
  affMat w (coeffPointLetterConstant S f) (coeffPointLetterTrans S f)

/-- The constant coefficient is the first-group affine square. -/
theorem coeffPointLetterValue_zero :
    coeffPointLetterValue S w 0 = coeffPointPencil S w none := by
  rfl

/-- A positive letter reads the corresponding last-group coefficient. -/
theorem coeffPointLetterValue_succ (f : Fin h) :
    coeffPointLetterValue S w (f.val + 1) = coeffPointPencil S w (some f) := by
  ext i j
  have hf : f.val + 1 ≤ h := f.isLt
  simp [coeffPointLetterValue, coeffPointPencil, coeffPointLetterConstant, coeffPointLetterTrans,
    affMat, affSeries, hf]

/-- A terminal inverse factor has no coefficient multiplying it. -/
theorem coeffPointLetterValue_terminal :
    coeffPointLetterValue S w (h + 1) = 1 := by
  ext i j
  simp [coeffPointLetterValue, coeffPointLetterConstant, coeffPointLetterTrans,
    affMat, affSeries, Matrix.one_apply, apply_ite]

private theorem coeffPointLetterHalves_square (f : ℕ) :
    (coeffPointLetterHalves S f).square w =
      fromBlocks 1 (-coeffPointLetterValue S w f) 0 1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp [LinSystem.square, coeffPointLetterHalves, coeffPointLetterValue, affMat, affSeries,
      Matrix.one_apply, apply_ite, Finset.sum_neg_distrib, add_comm]

/-- The inverse of the upper unitriangular state matrix. -/
noncomputable def coeffPointLetterInverse (f : ℕ) : Matrix (Fin (2 * s)) (Fin (2 * s)) E :=
  (fromBlocks 1 (coeffPointLetterValue S w f) 0 1).submatrix (coeffPointDouble s)
      (coeffPointDouble s)

/-- Fullness and exact value of the unitriangular letter realization. -/
theorem coeffPointLetterLin_value (f : ℕ) :
    let L := coeffPointLetterLin S f
    let J := coeffPointLetterInverse S w f
    L.square w * J = 1 ∧ J * L.square w = 1 ∧
      L.outMat w * J * L.inMat w = coeffPointLetterValue S w f := by
  dsimp only
  have hQ : (coeffPointLetterLin S f).square w =
      (fromBlocks 1 (-coeffPointLetterValue S w f) 0 1).submatrix (coeffPointDouble s)
        (coeffPointDouble s) := by
    unfold coeffPointLetterLin
    rw [square_reixSys, coeffPointLetterHalves_square]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ, coeffPointLetterInverse, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  · rw [hQ, coeffPointLetterInverse, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  · unfold coeffPointLetterLin
    rw [coeffPointLetterInverse, outMat_reixSys, inMat_reixSys,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    simp [LinSystem.outMat, LinSystem.inMat, coeffPointLetterHalves, fromCols_map,
      fromRows_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

end Counting
