module

public import SchubertCounting.Paper.CountingCoeffCompressTruncEnds
public import SchubertCounting.Paper.CountingCoeffPathIdentity

/-!
# Specializing a Laurent coefficient at a common full point

The finite truncation is an affine realization of any chosen coefficient. Comparing this
realization to another affine representation transfers the coefficient identity at full
central points. The truncation is used only to prove the identity.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S ι m n p : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {h N : ℕ}

local notation "FreeSeries" => MNSeries (CostGroup ι 0) E

/-- At a central point where both inverses exist and the first is integral, the coefficient
of the Laurent output agrees with the specialization of its affine representation. -/
theorem laurCoeffMat_eq_at_tensor (ψ : E →+* S)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n E)
    {U : Matrix p m (Laur E)} {V : Matrix m p (Laur E)} (U' : Matrix p n E)
    (V' : Matrix n p E) (hC : ∀ f, IsIntMat (C f)) (hU : IsIntMat U) (hV : IsIntMat V)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : ∀ f a b c, Commute (Y f a b) (ψ c))
    (h0 : IsUnit (Y none)) (j : Fin N)
    {B : Matrix m m (Laur FreeSeries)} {B' : Matrix n n FreeSeries}
    (hB : IsIntMat B) (hAB : letterPencilLaur C * B = 1)
    (hAB' : evalDivisionPencil MNSeries.C C' magnusLetter * B' = 1)
    (hD : laurCoeffMat (U.map (mapL MNSeries.C) * B * V.map (mapL MNSeries.C)) j.val =
      U'.map MNSeries.C * B' * V'.map MNSeries.C)
    {T : Matrix (m × Fin h) (m × Fin h) (Laur S)} {T' : Matrix (n × Fin h) (n × Fin h) S}
    (hT : IsIntMat T) (hQT : letterTensorLaur ψ C Y * T = 1)
    (hQT' : divisionPencilTensor ψ C' Y * T' = 1) :
    laurCoeffMat (rankKronR (U.map (mapL ψ)) * T * rankKronR (V.map (mapL ψ))) j.val =
      tensorBorderBlock ψ U' (1 : Matrix (Fin h) (Fin h) S) * T' * tensorBorderBlock ψ V' 1 := by
  let F := LetterCoefficients.costSeries (E := E) (0 : ι → ℤ)
  let hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hg : F.pencil (fun f => truncMat N (C f)) * truncMat N B = 1 := by
    change evalDivisionPencil MNSeries.C (fun f => truncMat N (C f)) magnusLetter *
      truncMat N B = 1
    rw [← truncMat_letterPencilLaur, ← truncMat_mul (isIntMat_letterPencilLaur C hC) hB,
      hAB, truncMat_one]
  have ht : divisionPencilTensor ψ (fun f => truncMat N (C f)) Y *
      (truncMat N T).submatrix (tensorTruncEquiv m N h) (tensorTruncEquiv m N h) = 1 := by
    rw [divisionPencilTensor_truncMat, Matrix.submatrix_mul_equiv,
      ← truncMat_mul (isIntMat_letterTensorLaur ψ C Y hC) hT, hQT, truncMat_one,
      Matrix.submatrix_one_equiv]
  rw [laurCoeffMat_eq_trunc_output_mapL MNSeries.C hU hB hV j] at hD
  rw [laurCoeffMat_eq_tens_trunc_output ψ hU hT hV j]
  exact affine_outputs_eq_at_tensor F ψ (fun f => truncMat N (C f)) C'
    (truncRhs hN V) V' (truncOutput j U) U' Y hY h0 hg hAB' hD ht hQT'

end Counting
