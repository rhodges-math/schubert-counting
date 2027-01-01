module

public import SchubertCounting.FPLinearAlgebra.ExtCodeOverStr
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Codes of polynomials over a coded field

For a `FPLinearAlgebra.FieldCode` `F`, a polynomial `f` over `F.K z` is written on `N`
coefficients by the codes of `f_0, …, f_{N-1}` (`FPPolynomials.polyEnc`); this is the code of
`f` when `deg f < N`, and of its truncation modulo `X^N` in general. The operations of this file
work on any vector of `N` codes (`FieldCode.vecEnc`) and act coefficientwise or by
convolution: sum, difference, scalar multiple, multiplication by `X^k`, the monomial `a X^k`,
and the product truncated at `N` coefficients. They compute on codes of polynomials without any
degree condition, because coefficient `i < N` of the results only depends on coefficients `≤ i`.

## Main definitions

* `FPPolynomials.polyEnc`, `FPPolynomials.addP`, `FPPolynomials.subP`, `FPPolynomials.smulP`,
  `FPPolynomials.shiftP`, `FPPolynomials.monoP`, `FPPolynomials.mulP`.

## Main results

* `FPPolynomials.mulP_vec`: the truncated product of coefficient vectors;
* `FPPolynomials.addP_poly`, …, `FPPolynomials.mulP_poly`: the operations on codes of
  polynomials.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra Polynomial Finset

variable (F : FieldCode)

/-- The code of a polynomial on `N` coefficients: the codes of `f_0, …, f_{N-1}`. -/
noncomputable def polyEnc (z : List Bool) (f : (F.K z)[X]) (N : ℕ) : List Bool :=
  F.vecEnc z f.coeff N

/-- The coefficientwise sum. -/
def addP (z : List Bool) (N : ℕ) (x y : List Bool) : List Bool :=
  (List.range N).flatMap fun i => fitTo (F.w z) (F.addC z (F.blk z x i) (F.blk z y i))

/-- The coefficientwise difference. -/
def subP (z : List Bool) (N : ℕ) (x y : List Bool) : List Bool :=
  (List.range N).flatMap fun i => fitTo (F.w z) (F.sub z (F.blk z x i) (F.blk z y i))

/-- The multiple by the scalar with code `a`. -/
def smulP (z : List Bool) (N : ℕ) (a x : List Bool) : List Bool :=
  (List.range N).flatMap fun i => fitTo (F.w z) (F.mul z a (F.blk z x i))

/-- Multiplication by `X^k`, truncated at `N` coefficients. -/
def shiftP (z : List Bool) (N k : ℕ) (x : List Bool) : List Bool :=
  (List.range N).flatMap fun i => if k ≤ i then F.blk z x (i - k) else F.zero z

/-- The monomial `a X^k` on `N` coefficients. -/
def monoP (z : List Bool) (N k : ℕ) (a : List Bool) : List Bool :=
  (List.range N).flatMap fun i => if i = k then fitTo (F.w z) a else F.zero z

/-- The product truncated at `N` coefficients: coefficient `k` is `∑_{i ≤ k} x_i y_{k-i}`. -/
def mulP (z : List Bool) (N : ℕ) (x y : List Bool) : List Bool :=
  (List.range N).flatMap fun k => F.sumC z (fun i => F.mul z (F.blk z x i) (F.blk z y (k - i)))
    (k + 1)

/-! ### Lengths -/

section Lengths

variable (z : List Bool) (N : ℕ)

/-- The sum has `N` codes. -/
theorem length_addP (x y : List Bool) : (addP F z N x y).length = N * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _

/-- The difference has `N` codes. -/
theorem length_subP (x y : List Bool) : (subP F z N x y).length = N * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _

/-- The monomial has `N` codes. -/
theorem length_monoP (k : ℕ) (a : List Bool) : (monoP F z N k a).length = N * F.w z :=
  length_flatMap_range_const _ _ _ fun i => by
    split_ifs
    · exact length_fitTo _ _
    · exact F.length_zero z

/-- The product has `N` codes. -/
theorem length_mulP (x y : List Bool) : (mulP F z N x y).length = N * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => F.length_sumC _ _ _

/-- The code of a polynomial has `N` codes. -/
theorem length_polyEnc (f : (F.K z)[X]) : (polyEnc F z f N).length = N * F.w z :=
  F.length_vecEnc _ _ _

end Lengths

/-! ### Vectors of codes -/

variable {F} {z : List Bool} {N : ℕ}

/-- Reading a code of a vector of codes. -/
theorem blk_vec {n : ℕ} (h : ℕ → F.K z) {l : ℕ} (hl : l < n) :
    F.blk z (F.vecEnc z h n) l = F.enc z (h l) :=
  F.blockOf_vecEnc z h hl

/-- Vectors agreeing below `N` have the same code. -/
theorem vecEnc_congr {h h' : ℕ → F.K z} (hh : ∀ i < N, h i = h' i) :
    F.vecEnc z h N = F.vecEnc z h' N :=
  List.flatMap_congr fun i hi => by rw [hh i (List.mem_range.mp hi)]

/-- A string built entry by entry from codes is a vector of codes. -/
theorem flatMap_eq_vecEnc {g : ℕ → List Bool} {h : ℕ → F.K z} (hg : ∀ i < N, g i = F.enc z (h i)) :
    (List.range N).flatMap g = F.vecEnc z h N :=
  List.flatMap_congr fun i hi => hg i (List.mem_range.mp hi)

/-- **The coefficientwise sum.** -/
theorem addP_vec (h₁ h₂ : ℕ → F.K z) :
    addP F z N (F.vecEnc z h₁ N) (F.vecEnc z h₂ N) = F.vecEnc z (fun i => h₁ i + h₂ i) N :=
  flatMap_eq_vecEnc fun i hi => by
    rw [blk_vec _ hi, blk_vec _ hi, F.addC_enc,
      fitTo_of_length (F.length_enc _ _)]

/-- **The coefficientwise difference.** -/
theorem subP_vec (h₁ h₂ : ℕ → F.K z) :
    subP F z N (F.vecEnc z h₁ N) (F.vecEnc z h₂ N) = F.vecEnc z (fun i => h₁ i - h₂ i) N :=
  flatMap_eq_vecEnc fun i hi => by
    rw [blk_vec _ hi, blk_vec _ hi, F.sub_enc,
      fitTo_of_length (F.length_enc _ _)]

/-- **The scalar multiple.** -/
theorem smulP_vec (a : F.K z) (h : ℕ → F.K z) :
    smulP F z N (F.enc z a) (F.vecEnc z h N) = F.vecEnc z (fun i => a * h i) N :=
  flatMap_eq_vecEnc fun i hi => by
    rw [blk_vec _ hi, F.mul_enc, fitTo_of_length (F.length_enc _ _)]

/-- **Multiplication by `X^k`.** -/
theorem shiftP_vec (k : ℕ) (h : ℕ → F.K z) :
    shiftP F z N k (F.vecEnc z h N) = F.vecEnc z (fun i => if k ≤ i then h (i - k) else 0) N :=
  flatMap_eq_vecEnc fun i hi => by
    split_ifs
    · exact blk_vec _ (by omega)
    · exact F.zero_eq z

/-- **The monomial `a X^k`.** -/
theorem monoP_vec (k : ℕ) (a : F.K z) :
    monoP F z N k (F.enc z a) = F.vecEnc z (fun i => if i = k then a else 0) N :=
  flatMap_eq_vecEnc fun i _ => by
    split_ifs
    · exact fitTo_of_length (F.length_enc _ _)
    · exact F.zero_eq z

/-- **The truncated product.** -/
theorem mulP_vec (h₁ h₂ : ℕ → F.K z) :
    mulP F z N (F.vecEnc z h₁ N) (F.vecEnc z h₂ N) =
      F.vecEnc z (fun k => ∑ i ∈ range (k + 1), h₁ i * h₂ (k - i)) N :=
  flatMap_eq_vecEnc fun k hk => F.sumC_enc z fun i hi => by
    rw [blk_vec _ (by omega), blk_vec _ (by omega), F.mul_enc]

/-! ### Polynomials -/

/-- **Sums of polynomials on codes.** -/
theorem addP_poly (f g : (F.K z)[X]) :
    addP F z N (polyEnc F z f N) (polyEnc F z g N) = polyEnc F z (f + g) N := by
  rw [polyEnc, polyEnc, addP_vec, polyEnc]
  exact vecEnc_congr fun i _ => (coeff_add f g i).symm

/-- **Differences of polynomials on codes.** -/
theorem subP_poly (f g : (F.K z)[X]) :
    subP F z N (polyEnc F z f N) (polyEnc F z g N) = polyEnc F z (f - g) N := by
  rw [polyEnc, polyEnc, subP_vec, polyEnc]
  exact vecEnc_congr fun i _ => (coeff_sub f g i).symm

/-- **Scalar multiples of polynomials on codes.** -/
theorem smulP_poly (a : F.K z) (f : (F.K z)[X]) :
    smulP F z N (F.enc z a) (polyEnc F z f N) = polyEnc F z (C a * f) N := by
  rw [polyEnc, smulP_vec, polyEnc]
  exact vecEnc_congr fun i _ => (coeff_C_mul f).symm

/-- **Multiplication by `X^k` on codes.** -/
theorem shiftP_poly (k : ℕ) (f : (F.K z)[X]) :
    shiftP F z N k (polyEnc F z f N) = polyEnc F z (X ^ k * f) N := by
  rw [polyEnc, shiftP_vec, polyEnc]
  exact vecEnc_congr fun i _ => (coeff_X_pow_mul' f k i).symm

/-- **Monomials on codes.** -/
theorem monoP_poly (k : ℕ) (a : F.K z) :
    monoP F z N k (F.enc z a) = polyEnc F z (C a * X ^ k) N := by
  rw [monoP_vec, polyEnc]
  exact vecEnc_congr fun i _ => (coeff_C_mul_X_pow a k i).symm

/-- **Products of polynomials on codes**, truncated at `N` coefficients. -/
theorem mulP_poly (f g : (F.K z)[X]) :
    mulP F z N (polyEnc F z f N) (polyEnc F z g N) = polyEnc F z (f * g) N := by
  rw [polyEnc, polyEnc, mulP_vec, polyEnc]
  exact vecEnc_congr fun k _ => by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end FPPolynomials
