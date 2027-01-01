module

public import SchubertCounting.Paper.CountingCoeffCompressTrunc
public import SchubertCounting.Paper.CountingCoeffPathTensorBorder

/-!
# The ends of a truncated affine system

Embedding the coefficient ring commutes with the finite input and output maps. At a tensor
substitution these maps repeat the original ends on each copy. Reading a prescribed degree
after a tensor evaluation therefore agrees with evaluating the truncated system's output.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S m n p : Type*} [DivisionRing E] [DivisionRing S] {N h : ℕ}

/-- Embedding the coefficients commutes with the truncated input. -/
theorem truncInput_mapL (φ : E →+* S) (V : Matrix n p (Laur E)) (hn : 0 < N) :
    truncRhs hn (V.map (mapL φ)) = (truncRhs hn V).map φ := by
  refine Matrix.ext fun ⟨r, a⟩ c => ?_
  simp [truncRhs, truncMat, coeffL_mapL]

/-- Embedding the coefficients commutes with the truncated output. -/
theorem truncOutput_mapL (φ : E →+* S) (U : Matrix m n (Laur E)) (j : Fin N) :
    truncOutput j (U.map (mapL φ)) = (truncOutput j U).map φ := by
  refine Matrix.ext fun r ⟨c, a⟩ => ?_
  by_cases ha : (a : ℕ) ≤ j <;> simp [truncOutput, truncMat, coeffL_mapL, ha]

/-- After extending the constants, reading a Laurent coefficient amounts to evaluating the
corresponding truncated input and output maps. -/
theorem laurCoeffMat_eq_trunc_output_mapL [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (φ : E →+* S) {U : Matrix m n (Laur E)}
    {B : Matrix n n (Laur S)} {V : Matrix n p (Laur E)}
    (hU : IsIntMat U) (hB : IsIntMat B) (hV : IsIntMat V) (j : Fin N) :
    laurCoeffMat (U.map (mapL φ) * B * V.map (mapL φ)) j.val =
      (truncOutput j U).map φ * truncMat N B *
        (truncRhs (lt_of_le_of_lt (Nat.zero_le _) j.isLt) V).map φ := by
  have hu : IsIntMat (U.map (mapL φ)) := fun i k => isIntL_mapL (hU i k)
  have hv : IsIntMat (V.map (mapL φ)) := fun i k => isIntL_mapL (hV i k)
  have h := laurCoeffMat_eq_trunc_output hu hB hv j
  rw [truncOutput_mapL, truncInput_mapL] at h
  exact h

/-- Repeating the truncated output over tensor copies equals truncating the repeated output. -/
theorem tensorBorderBlock_truncOutput (φ : E →+* S) (U : Matrix m n (Laur E)) (j : Fin N) :
    tensorBorderBlock φ (truncOutput j U) (1 : Matrix (Fin h) (Fin h) S) =
      (truncOutput j (rankKronR (U.map (mapL φ)))).submatrix id (tensorTruncEquiv n N h) := by
  refine Matrix.ext fun ⟨r, i⟩ ⟨⟨c, a⟩, k⟩ => ?_
  by_cases ha : a ≤ j <;> by_cases hi : i = k <;>
    simp [tensorBorderBlock, truncOutput, truncMat, tensorTruncEquiv, rankKronR,
      Matrix.one_apply, coeffL_mapL, coeffL_zero, ha, hi]

/-- Repeating the truncated input over tensor copies equals truncating the repeated input. -/
theorem tensorBorderBlock_truncInput (φ : E →+* S) (V : Matrix n p (Laur E)) (hN : 0 < N) :
    tensorBorderBlock φ (truncRhs hN V) (1 : Matrix (Fin h) (Fin h) S) =
      (truncRhs hN (rankKronR (V.map (mapL φ)))).submatrix (tensorTruncEquiv n N h) id := by
  refine Matrix.ext fun ⟨⟨r, a⟩, i⟩ ⟨c, k⟩ => ?_
  by_cases hi : i = k <;>
    simp [tensorBorderBlock, truncRhs, truncMat, tensorTruncEquiv, rankKronR,
      Matrix.one_apply, coeffL_mapL, coeffL_zero, hi]

/-- The tensor output of a truncated pencil is the desired matrix of Laurent coefficients. -/
theorem laurCoeffMat_eq_tens_trunc_output [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (φ : E →+* S) {U : Matrix m n (Laur E)}
    {B : Matrix (n × Fin h) (n × Fin h) (Laur S)} {V : Matrix n p (Laur E)}
    (hU : IsIntMat U) (hB : IsIntMat B) (hV : IsIntMat V) (j : Fin N) :
    laurCoeffMat (rankKronR (U.map (mapL φ)) * B * rankKronR (V.map (mapL φ))) j.val =
      tensorBorderBlock φ (truncOutput j U) (1 : Matrix (Fin h) (Fin h) S) *
        ((truncMat N B).submatrix (tensorTruncEquiv n N h) (tensorTruncEquiv n N h)) *
        tensorBorderBlock φ (truncRhs (lt_of_le_of_lt (Nat.zero_le _) j.isLt) V)
          (1 : Matrix (Fin h) (Fin h) S) := by
  rw [tensorBorderBlock_truncOutput, tensorBorderBlock_truncInput, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  refine laurCoeffMat_eq_trunc_output (fun p q => ?_) hB (fun p q => ?_) j
  · unfold rankKronR
    split_ifs
    · exact isIntL_mapL (hU _ _)
    · exact isIntL_zero
  · unfold rankKronR
    split_ifs
    · exact isIntL_mapL (hV _ _)
    · exact isIntL_zero

end Counting
