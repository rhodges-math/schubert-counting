import SchubertCounting.FPLinearAlgebra.ExtCodeOver
import SchubertCounting.FPPolynomials.Codes
import SchubertCounting.FPPolynomials.CodesFP
import SchubertCounting.FPPolynomials.Degree
import SchubertCounting.FPPolynomials.DivMath
import SchubertCounting.FPPolynomials.Div
import SchubertCounting.FPPolynomials.Gcd
import SchubertCounting.FPPolynomials.XgcdMath
import SchubertCounting.FPPolynomials.Xgcd
import SchubertCounting.FPPolynomials.PowModMath
import SchubertCounting.FPPolynomials.PowMod
import SchubertCounting.FPPolynomials.Series
import SchubertCounting.FPPolynomials.DetMath
import SchubertCounting.FPPolynomials.Det

/-!
# Polynomial-time polynomial arithmetic over fields with polynomial-time codes

For a `FPLinearAlgebra.FieldCode` `F`, polynomials over `F.K z` are coded by the codes of their
first `N` coefficients (`FPPolynomials.polyEnc`). On these codes, in polynomial time:

* sums, scalar multiples, shifts and products (`FPPolynomials.Codes`, `FPPolynomials.CodesFP`);
* degree, leading coefficient, division with remainder (`FPPolynomials.Degree`,
  `FPPolynomials.Div`);
* the gcd by Euclid's algorithm and its monic form (`FPPolynomials.Gcd`), and the extended
  Euclidean algorithm with Bezout coefficients (`FPPolynomials.Xgcd`);
* powers modulo a polynomial by repeated squaring, the exponent in binary
  (`FPPolynomials.PowMod`);
* products and inverses of truncated power series (`FPPolynomials.Series`);
* the determinant of a square matrix by Gauss–Jordan elimination (`FPPolynomials.Det`).

`FPLinearAlgebra.FieldCode.extCodeOver` codes the extension `F.K z [X] / (q)` of any coded field by
an irreducible monic `q` given by its coefficient codes.
-/
