module

public import SchubertCounting.FPLinearAlgebra.GaussJordan
public import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon
public import SchubertCounting.FPLinearAlgebra.GaussJordanKernel
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolve
public import SchubertCounting.FPLinearAlgebra.GaussJordanRank
public import SchubertCounting.FPLinearAlgebra.FieldCode
public import SchubertCounting.FPLinearAlgebra.GaussJordanStr
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP
public import SchubertCounting.FPLinearAlgebra.GaussJordanOut
public import SchubertCounting.FPLinearAlgebra.GaussJordanOutFP
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS
public import SchubertCounting.FPLinearAlgebra.ZModCode
public import SchubertCounting.FPLinearAlgebra.ExtCode
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith
public import SchubertCounting.FPLinearAlgebra.ExtCodeOver

/-!
# Polynomial-time linear algebra over fields with polynomial-time codes

Gauss–Jordan elimination over any field (rank, kernel basis, solutions), its run on codes of a
`FPLinearAlgebra.FieldCode` in polynomial time, and the codes of the prime fields `𝔽_p`
(`FPLinearAlgebra.zmodCode`) and of the simple extensions `K[X]/(q)` of coded fields, for example
`𝔽_p[X]/(q)` (`FPLinearAlgebra.FieldCode.extCodeOver`).
-/

@[expose] public section
