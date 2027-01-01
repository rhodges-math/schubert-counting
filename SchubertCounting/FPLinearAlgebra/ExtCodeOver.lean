module

public import SchubertCounting.FPLinearAlgebra.ExtCodeOverEnc

/-!
# The code of a simple extension of a coded field

For a `FPLinearAlgebra.FieldCode` `F`, `FPLinearAlgebra.FieldCode.extCodeOver` is the
`FieldCode` of the fields `F.K z[X]/(q)` for `q = X^e + c_{e-1} X^(e-1) + ⋯ + c_0` irreducible
over `F.K z`, with `e = Ee z` a polynomial-time number and the coefficients given by a
polynomial-time string of their codes. Elements are written by their `e` coordinates in
`1, θ, …, θ^(e-1)`, each a code of `F`; the inverse of `a ≠ 0` is computed by solving the
linear system of multiplication by `a` over `F` (`FPLinearAlgebra.FieldCode.solveS`). The base
can be any coded field, for example `FPLinearAlgebra.zmodCode` or again an extension, so towers
of finite fields are coded fields. With `extCodeOver`, all of the elimination results of this
library (rank, kernel basis, solving) hold over the extension.

## Main definitions

* `FPLinearAlgebra.FieldCode.extCodeOver F Ee c CS hE hCS hcs hpos hirr`.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

namespace FieldCode

variable (F : FieldCode) (Ee : List Bool → ℕ) (c : (z : List Bool) → ℕ → F.K z)
  (CS : List Bool → List Bool) (hE : UnaryFn Ee) (hCS : CS ∈ FP)
  (hcs : ∀ z, CS z = F.vecEnc z (c z) (Ee z)) (hpos : ∀ z, 0 < Ee z)
  (hirr : ∀ z, Irreducible (xsPoly (Ee z) (c z)))

/-- **The code of the simple extensions `F.K z[X]/(q)`**, `q = X^e + ∑_{l<e} c_l X^l`
irreducible, with `e = Ee z` and the codes of the coefficients `CS z`. -/
noncomputable def extCodeOver : FieldCode where
  K z := AdjoinRoot (xsPoly (Ee z) (c z))
  field z := haveI : Fact (Irreducible (xsPoly (Ee z) (c z))) := ⟨hirr z⟩
    inferInstance
  decEq _ := Classical.decEq _
  w z := Ee z * F.w z
  enc z a := F.xsEnc z (Ee z) (c z) a
  sub z := F.xsSub z (Ee z)
  mul z := F.xsMul z (Ee z) (CS z)
  inv z := F.xsInv z (Ee z) (CS z)
  isZero z := F.xsIsZero z (Ee z)
  zero z := F.xsZero z (Ee z)
  one z := F.xsOne z (Ee z)
  w_unary := hE.mul F.w_unary
  sub_FP hC hX hY := F.xsSub_FP hC (hE.comp hC) hX hY
  mul_FP hC hX hY := F.xsMul_FP hC (hE.comp hC) (mem_FP_comp hC hCS) hX hY
  inv_FP hC hX := F.xsInv_FP hC (hE.comp hC) (mem_FP_comp hC hCS) hX
  isZero_FP hC hX := F.xsIsZero_FP hC (hE.comp hC) hX
  zero_FP := F.xsZero_FP id_mem_FP hE
  one_FP := F.xsOne_FP id_mem_FP hE
  length_enc z a := length_xsEnc a
  sub_enc z a b := xsSub_enc a b
  mul_enc z a b := xsMul_enc (hpos z) (hcs z) a b
  inv_enc z a := by
    have : Fact (Irreducible (xsPoly (Ee z) (c z))) := ⟨hirr z⟩
    exact xsInv_enc (hpos z) (hcs z) a
  isZero_enc z a := xsIsZero_enc a
  zero_eq z := xsZero_eq
  one_eq z := xsOne_eq (hpos z)

end FieldCode

end FPLinearAlgebra
