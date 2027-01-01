module

public import SchubertCounting.Paper.CountingCoeffPathPointInverseSpec
public import SchubertCounting.Paper.CountingCoeffPathReach

/-!
# The value of an inverse-copy system

Substituting a last-group tuple leaves a first-group system. An inverse of the
substituted square is an inverse of its state matrix, and the two ports extract
the selected copy block.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra FPNormRank LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (Y : Fin h → Matrix (Fin d) (Fin d) (F.K z))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w
local notation "const" => (algebraMap (F.K z) E)

/-- The last-group pencil, with first-group affine square as its constant coefficient. -/
noncomputable def coeffPointPencil : Option (Fin h) → Matrix (Fin s) (Fin s) E
  | none => affMat w S.Q₀ (coeffPathFirstMatrix S)
  | some f => (coeffPathLastMatrix S f).map const

/-- The square before numbering the state pairs is the tensor at the selected point. -/
theorem coeffPointInverseBlockPair_square (a b : Fin d) :
    (coeffPointInverseBlockPair S Y a b).square w =
        tensMat (coeffPointPencil S w) (optLetter Y) := by
  ext p q
  rcases p with ⟨i, p⟩
  rcases q with ⟨j, q⟩
  by_cases hpq : p = q
  · simp [LinSystem.square, affMat, affSeries, coeffPointInverseBlockPair, tensMat, optLetter,
      coeffPointPencil, hpq, Fintype.sum_option, map_mul, add_right_comm]
  · simp [LinSystem.square, affMat, affSeries, coeffPointInverseBlockPair, tensMat, optLetter,
      coeffPointPencil, hpq, Fintype.sum_option, map_mul]

private theorem coeffPointInverseBlockPair_value (a b : Fin d)
    (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E) :
    (coeffPointInverseBlockPair S Y a b).outMat w * A *
      (coeffPointInverseBlockPair S Y a b).inMat w = copyBlock A a b := by
  refine Matrix.ext fun i j => ?_
  simp [LinSystem.outMat, LinSystem.inMat, coeffPointInverseBlockPair, copyBlock,
    Matrix.mul_apply, Fintype.sum_prod_type, apply_ite, ite_mul, ite_and]

/-- The packed inverse-block writer realizes the indicated block of a full point inverse. -/
theorem coeffPointInverseBlockLin_value (a b : Fin d)
    (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (h₁ : tensMat (coeffPointPencil S w) (optLetter Y) * A = 1)
    (h₂ : A * tensMat (coeffPointPencil S w) (optLetter Y) = 1) :
    let T := coeffPointInverseBlockLin S Y a b
    let e := (finProdFinEquiv : Fin s × Fin d ≃ Fin (s * d)).symm
    let J := A.submatrix e e
    T.square w * J = 1 ∧ J * T.square w = 1 ∧
      T.outMat w * J * T.inMat w = copyBlock A a b := by
  dsimp only
  have hq := square_reixSys (coeffPointInverseBlockPair S Y a b) finProdFinEquiv.symm
    (Equiv.refl _) (Equiv.refl _) w
  change (coeffPointInverseBlockLin S Y a b).square w = _ at hq
  rw [coeffPointInverseBlockPair_square] at hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hq, Matrix.submatrix_mul_equiv, h₁, Matrix.submatrix_one_equiv]
  · rw [hq, Matrix.submatrix_mul_equiv, h₂, Matrix.submatrix_one_equiv]
  · unfold coeffPointInverseBlockLin
    rw [outMat_reixSys, inMat_reixSys, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact coeffPointInverseBlockPair_value S Y w a b A

end Counting
