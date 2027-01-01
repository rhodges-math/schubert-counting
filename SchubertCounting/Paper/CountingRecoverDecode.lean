module

public import SchubertCounting.Paper.CountingRecoverIndex
public import SchubertCounting.Ellipsoid.WordSem

/-!
# Word arithmetic for reading a perturbed value

The vertex selected by the perturbed objective is read from a perturbed value `v` by the remainder
`r = v mod M` and the digits `⌊r / P⌋ mod B`. These are computed with the word division
`Ellipsoid.fdivW`, which is exact on integers that fit the word width (`Counting.VecVer.digW_eq`),
and a nonnegative digit is read back as a natural number. Also the bounds used for the word widths:
`|rdW W x t| ≤ 2^W`, `N + 1 ≤ 2^N`, and `0 ≤ Ω_e ≤ 2^{N + N(N+1)(2N+4)}`.
-/

@[expose] public section

namespace Counting.VecVer

open Finset Complexity LinearProgramming

/-- A string read as a word is at most `2^{length}` in absolute value. -/
theorem abs_wordInt_le (x : List Bool) : |wordInt x| ≤ 2 ^ x.length := by
  have h := Nat.fromBitsLE_lt_pow_length x
  rw [← Complexity.binValLE_eq_fromBitsLE] at h
  have h' : (binValLE x : ℤ) < 2 ^ x.length := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ binValLE x := Int.natCast_nonneg _
  unfold wordInt
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg h0]; exact h'.le

/-- The remainder `v - M ⌊v / M⌋` computed with word division. -/
def remW (W : ℕ) (v M : ℤ) : ℤ := v - M * Ellipsoid.fdivW W v M

/-- The digit `⌊r / P⌋ mod B` computed with word division. -/
def digW (W : ℕ) (B r P : ℤ) : ℤ :=
  Ellipsoid.fdivW W r P - B * Ellipsoid.fdivW W (Ellipsoid.fdivW W r P) B

/-- The word digit is the digit. -/
theorem digW_eq {W : ℕ} {B r P : ℤ} (hr : Fits W r) (hr0 : 0 ≤ r) (hP : Fits W P) (hP0 : 0 < P)
    (hB : Fits W B) (hB0 : 0 < B) : digW W B r P = r / P % B := by
  have hq : Ellipsoid.fdivW W r P = r / P := Ellipsoid.fdivW_eq hr hP hP0
  have hqf : Fits W (r / P) := by
    unfold Fits at hr ⊢
    rw [abs_of_nonneg (Int.ediv_nonneg hr0 hP0.le)]
    rw [abs_of_nonneg hr0] at hr
    exact lt_of_le_of_lt (Int.ediv_le_self _ hr0) hr
  rw [digW, hq, Ellipsoid.fdivW_eq hqf hB hB0, Int.emod_def]

/-- `N + 1 ≤ 2^N`. -/
theorem succ_le_two_pow (N : ℕ) : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self

/-- `R ≤ 2^{(N+1)(2N+4)}` for the radix `R = (2N + 1)^{2N+4}`. -/
theorem vecRadix_le (n : ℕ) :
    vecRadix n ≤ 2 ^ ((numLower n + 1) * (2 * numLower n + 4)) := by
  rw [vecRadix, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have : 2 * numLower n + 1 ≤ 2 ^ (numLower n + 1) := by
    have := succ_le_two_pow (numLower n); rw [pow_succ]; omega
  exact_mod_cast this

/-- The exponent `N + N (N + 1)(2N + 4)` of the bound on `Ω`. -/
def omB (N : ℕ) : ℕ := N + N * ((N + 1) * (2 * N + 4))

/-- **`0 ≤ Ω_e ≤ 2^{N + N(N+1)(2N+4)}`.** -/
theorem abs_omegaZ_le {n : ℕ} (e : LowerPos n) : |omegaZ n e| ≤ 2 ^ omB (numLower n) := by
  rw [abs_of_nonneg (omegaZ_nonneg e)]
  refine (omegaZ_le e).trans ?_
  rw [omB, pow_add, pow_mul]
  have h1 : (numLower n : ℤ) ≤ 2 ^ numLower n := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : vecRadix n ^ numLower n ≤
      (2 ^ ((numLower n + 1) * (2 * numLower n + 4))) ^ numLower n :=
    pow_le_pow_left₀ (by have := one_le_vecRadix n; omega) (vecRadix_le n) _
  rw [← pow_mul, mul_comm ((numLower n + 1) * (2 * numLower n + 4)), pow_mul] at h2
  exact mul_le_mul h1 h2 (pow_nonneg (by have := one_le_vecRadix n; omega) _) (by positivity)

end Counting.VecVer
