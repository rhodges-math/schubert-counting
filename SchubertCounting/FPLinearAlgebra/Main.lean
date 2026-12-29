import SchubertCounting.FPLinearAlgebra.GaussJordan
import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon
import SchubertCounting.FPLinearAlgebra.GaussJordanKernel
import SchubertCounting.FPLinearAlgebra.GaussJordanSolve
import SchubertCounting.FPLinearAlgebra.GaussJordanRank
import SchubertCounting.FPLinearAlgebra.FieldCode
import SchubertCounting.FPLinearAlgebra.GaussJordanStr
import SchubertCounting.FPLinearAlgebra.GaussJordanFP
import SchubertCounting.FPLinearAlgebra.GaussJordanOut
import SchubertCounting.FPLinearAlgebra.GaussJordanOutFP
import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS
import SchubertCounting.FPLinearAlgebra.ZModCode
import SchubertCounting.FPLinearAlgebra.ExtCode
import SchubertCounting.FPLinearAlgebra.ExtCodeArith
import SchubertCounting.FPLinearAlgebra.ExtCodeOver

/-!
# Polynomial-time linear algebra over fields with polynomial-time codes

Gauss–Jordan elimination over any field (rank, kernel basis, solutions), its run on codes of a
`FPLinearAlgebra.FieldCode` in polynomial time, and the codes of the prime fields `𝔽_p`
(`FPLinearAlgebra.zmodCode`) and of the simple extensions `K[X]/(q)` of coded fields, for example
`𝔽_p[X]/(q)` (`FPLinearAlgebra.FieldCode.extCodeOver`).
-/
