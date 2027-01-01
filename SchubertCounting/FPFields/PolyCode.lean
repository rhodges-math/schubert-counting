module

public import SchubertCounting.FPLinearAlgebra.FieldCode
public import SchubertCounting.FPPolynomials.Gcd
public import SchubertCounting.FPPolynomials.PowMod
public import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Polynomials over a coded field

A polynomial over the field `K z` of a `FPLinearAlgebra.FieldCode` is written by the codes of
its coefficients `f₀, …, f_{n-1}` (`FPFields.polyEnc`, `n` slots). This file gives the degree on
codes (`FPFields.degS`), the subtraction of a constant (`FPFields.subCS`), and the two
operations on polynomial codes used for the field towers, from `FPPolynomials`: the monic greatest
common divisor (`FPFields.gcdS`) and the remainders of the powers of `X` (`FPFields.powModS`).
-/

@[expose] public section

namespace FPFields

open Polynomial Complexity LinearProgramming FPLinearAlgebra

variable (F : FPLinearAlgebra.FieldCode)

/-- The code of a polynomial with `n` coefficient slots. -/
noncomputable def polyEnc (z : List Bool) (f : (F.K z)[X]) (n : ℕ) : List Bool :=
  F.vecEnc z (fun i => f.coeff i) n

/-- **The monic gcd on codes** with `n` slots: Euclid's algorithm on codes
(`FPPolynomials.gcdS`), then division by the leading coefficient (`FPPolynomials.monicS`). -/
def gcdS (z : List Bool) (n : ℕ) (a b : List Bool) : List Bool :=
  FPPolynomials.monicS F z n
    (FPPolynomials.gcdS F z n (fitTo (n * F.w z) a) (fitTo (n * F.w z) b))

/-- **The code of `X^k mod f`** (`n` slots) from the code of a monic `f` of degree `n`
(`n + 1` slots): repeated squaring modulo `f` (`FPPolynomials.powModS`) with the binary digits of
`k`. -/
def powModS (z : List Bool) (n k : ℕ) (sf : List Bool) : List Bool :=
  (FPPolynomials.powModS F z (n + 1) sf (FPPolynomials.monoP F z (n + 1) 1 (F.one z))
    (Nat.toBitsLE k k)).take (n * F.w z)

variable {F}

/-- The code with `n` slots has `n` codes. -/
theorem length_polyEnc {z : List Bool} (f : (F.K z)[X]) (n : ℕ) :
    (polyEnc F z f n).length = n * F.w z := by
  rw [polyEnc, FieldCode.length_vecEnc]

/-- The monic gcd on codes is polynomial-time. -/
theorem gcdS_FP {Z A B : List Bool → List Bool} {Nn : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hB : B ∈ FP) (hN : UnaryFn Nn) :
    (fun q => gcdS F (Z q) (Nn q) (A q) (B q)) ∈ FP := by
  have hW := hN.mul (F.w_unary.comp hZ)
  exact FPPolynomials.monicS_FP F hZ hN (FPPolynomials.gcdS_FP F hZ hN (fitTo_mem_FP hW hA)
    (fitTo_mem_FP hW hB) (fun _ => length_fitTo _ _) fun _ => length_fitTo _ _)

/-- **The monic gcd on codes** computes `normalize (gcd a b)`. -/
theorem gcdS_enc {z : List Bool} {n : ℕ} {a b : (F.K z)[X]}
    (ha : a.natDegree < n) (hb : b.natDegree < n) :
    gcdS F z n (polyEnc F z a n) (polyEnc F z b n) =
      polyEnc F z (normalize (EuclideanDomain.gcd a b)) n := by
  rw [gcdS, fitTo_of_length (length_polyEnc a n), fitTo_of_length (length_polyEnc b n)]
  exact FPPolynomials.gcdMonic_poly (by omega)
    (degree_le_natDegree.trans_lt (by exact_mod_cast ha))
    (degree_le_natDegree.trans_lt (by exact_mod_cast hb))

/-- The power remainders on codes are polynomial-time. -/
theorem powModS_FP {Z A : List Bool → List Bool} {Nn Kk : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hN : UnaryFn Nn) (hK : UnaryFn Kk) :
    (fun q => powModS F (Z q) (Nn q) (Kk q) (A q)) ∈ FP := by
  have hN1 := hN.add (UnaryFn.const 1)
  exact take_mem_FP (FPPolynomials.powModS_FP F hZ hN1 hA
    (FPPolynomials.monoP_FP F hZ hN1 (UnaryFn.const 1) (F.one_FP' hZ)) (toBitsLE_mem_FP hK hK))
    (hN.mul (F.w_unary.comp hZ))

variable (F)

/-- The degree on codes with `n` slots: the last slot with a nonzero code (`0` if none). -/
def degS (z : List Bool) (n : ℕ) (s : List Bool) : ℕ :=
  n - 1 - firstIdx (fun j => F.isZero z (blockOf (F.w z) s (n - 1 - j)) = false) n

/-- The code of `f - c` from the code of `f` and the code of `c`. -/
def subCS (z : List Bool) (s c : List Bool) : List Bool :=
  F.sub z (blockOf (F.w z) s 0) c ++ s.drop (F.w z)

variable {F} {z : List Bool}

/-- Reading a coefficient of a code. -/
theorem blockOf_polyEnc (f : (F.K z)[X]) {n i : ℕ} (hi : i < n) :
    blockOf (F.w z) (polyEnc F z f n) i = F.enc z (f.coeff i) :=
  F.blockOf_vecEnc z _ hi

/-- **The degree on codes.** -/
theorem degS_polyEnc (f : (F.K z)[X]) {n : ℕ} (hn : f.natDegree < n) :
    degS F z n (polyEnc F z f n) = f.natDegree := by
  unfold degS
  by_cases hf : f = 0
  · subst hf
    have : firstIdx (fun j => F.isZero z (blockOf (F.w z) (polyEnc F z 0 n) (n - 1 - j)) = false)
        n = n := firstIdx_eq_of le_rfl (fun k hk => by
          rw [blockOf_polyEnc _ (by omega), coeff_zero, F.isZero_enc]; simp) (fun h => by omega)
    rw [this, natDegree_zero]; omega
  · have : firstIdx (fun j => F.isZero z (blockOf (F.w z) (polyEnc F z f n) (n - 1 - j)) = false)
        n = n - 1 - f.natDegree := by
      refine firstIdx_eq_of (by omega) (fun k hk => ?_) (fun _ => ?_)
      · rw [blockOf_polyEnc _ (by omega), F.isZero_enc,
          coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
      · rw [blockOf_polyEnc _ (by omega), F.isZero_enc, show n - 1 - (n - 1 - f.natDegree) =
          f.natDegree by omega]
        simpa using hf
    rw [this]; omega

/-- Codes with more slots: the extra coefficients are `0`. -/
theorem polyEnc_add (f : (F.K z)[X]) (n k : ℕ) :
    polyEnc F z f (n + k) = polyEnc F z f n ++
      (List.range k).flatMap fun i => F.enc z (f.coeff (n + i)) := by
  unfold polyEnc FieldCode.vecEnc
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

/-- **Subtracting a constant on codes.** -/
theorem subCS_polyEnc (f : (F.K z)[X]) (c : F.K z) {n : ℕ} (hn : 0 < n) :
    subCS F z (polyEnc F z f n) (F.enc z c) = polyEnc F z (f - C c) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  unfold subCS
  rw [blockOf_polyEnc _ hn, polyEnc_add f 1 m, polyEnc_add (f - C c) 1 m,
    List.drop_left' (by rw [polyEnc, FieldCode.length_vecEnc, one_mul]), F.sub_enc]
  congr 1
  · simp [polyEnc, FieldCode.vecEnc]
  · refine List.flatMap_congr fun i _ => ?_
    rw [coeff_sub, coeff_C, ite_eq_right (by omega), sub_zero]

/-- The first slots of a code. -/
theorem take_polyEnc (f : (F.K z)[X]) {n N : ℕ} (h : n ≤ N) :
    (polyEnc F z f N).take (n * F.w z) = polyEnc F z f n := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  rw [polyEnc_add, List.take_left' (by rw [polyEnc, FieldCode.length_vecEnc])]

/-- Codes of the same polynomial with slots of zero coefficients added. -/
theorem polyEnc_pad (f : (F.K z)[X]) {n N : ℕ} (h : n ≤ N) (hf : f.natDegree < n ∨ f = 0) :
    polyEnc F z f N = polyEnc F z f n ++
      (List.range (N - n)).flatMap fun _ => F.zero z := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  rw [polyEnc_add, Nat.add_sub_cancel_left]
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  rw [F.zero_eq]
  rcases hf with hf | hf
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hf, coeff_zero]

/-! ### Polynomial time -/

/-- The degree on codes is a polynomial-time number. -/
theorem degS_unary {Z S : List Bool → List Bool} {Nn : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hN : UnaryFn Nn) : UnaryFn fun q => degS F (Z q) (Nn q) (S q) := by
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hblk : (fun y => blockOf (F.w (Z (pairFst y))) (S (pairFst y))
      (Nn (pairFst y) - 1 - (pairSnd y).length)) ∈ FP :=
    blockOf_mem_FP (F.w_unary.comp h1) (mem_FP_comp pairFst_mem_FP hS)
      (((hN.comp pairFst_mem_FP).sub (UnaryFn.const 1)).sub UnaryFn.idx)
  have hz := (F.isZero_fpPred h1 hblk).not
  have hfi := UnaryFn.firstIdx_of_iff hN (p := fun q j => F.isZero (Z q)
    (blockOf (F.w (Z q)) (S q) (Nn q - 1 - j)) = false) (r := fun y => ¬ F.isZero (Z (pairFst y))
    (blockOf (F.w (Z (pairFst y))) (S (pairFst y)) (Nn (pairFst y) - 1 - (pairSnd y).length))
      = true) hz fun q j _ => by
        simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Bool.not_eq_true]
  exact ((hN.sub (UnaryFn.const 1)).sub hfi).of_eq fun q => rfl

/-- Subtracting a constant on codes is polynomial-time. -/
theorem subCS_FP {Z S C : List Bool → List Bool} (hZ : Z ∈ FP) (hS : S ∈ FP) (hC : C ∈ FP) :
    (fun q => subCS F (Z q) (S q) (C q)) ∈ FP :=
  Cobham.appendFn_mem_FP (F.sub_FP hZ (blockOf_mem_FP (F.w_unary.comp hZ) hS (UnaryFn.const 0))
    hC) (drop_mem_FP hS (F.w_unary.comp hZ))

/-- **The power remainders on codes** compute `X^k mod f`. -/
theorem powModS_enc {z : List Bool} {n : ℕ} (k : ℕ) {f : (F.K z)[X]}
    (hf : f.Monic) (hn : f.natDegree = n) :
    powModS F z n k (polyEnc F z f (n + 1)) = polyEnc F z (X ^ k %ₘ f) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [powModS, zero_mul, List.take_zero]
    simp only [polyEnc, FieldCode.vecEnc, List.range_zero, List.flatMap_nil]
  have hX : FPPolynomials.monoP F z (n + 1) 1 (F.one z) = FPPolynomials.polyEnc F z X (n + 1) := by
    rw [F.one_eq, FPPolynomials.monoP_poly, C_1, one_mul, pow_one]
  have hq : f.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hf.ne_zero, hn]; exact_mod_cast Nat.lt_succ_self n
  have hb : (X : (F.K z)[X]).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_X]; exact_mod_cast (by omega : 1 < n + 1)
  have hpm := FPPolynomials.powModS_poly (F := F) (z := z) hf.ne_zero hq hb (Nat.toBitsLE k k)
  rw [powModS, hX, show polyEnc F z f (n + 1) = FPPolynomials.polyEnc F z f (n + 1) from rfl, hpm,
    binValLE_toBitsLE, Nat.mod_eq_of_lt Nat.lt_two_pow_self, ← modByMonic_eq_mod _ hf]
  exact take_polyEnc _ (Nat.le_succ n)

end FPFields
