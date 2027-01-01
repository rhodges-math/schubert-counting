module

public import SchubertCounting.Paper.CountingVectorBlocksRatCode
public import SchubertCounting.Paper.CountingVectorPacking
public import SchubertCounting.Paper.CountingAnchorPencilCostsSpec
public import SchubertCounting.Paper.CountingRecoverDecode

/-!
# The integer packing `enc` of Corollary 6.13 from the code of `ν`

From the code of `ν(q_1), …, ν(q_m) ∈ ℚ^k` (`n = mk` coordinates, code width `w`) and the
degree bound `B = t h²`, we compute, as in the proof of Corollary 6.13:

* `vbDen`: `d_ν`, the product of the denominators of all coordinates;
* `vbNum`: the integer coordinates of `d_ν ν(q_i)`;
* `vbBound`: a bound `R' = 2^{w(n+1)}` with `d_ν ν(q_i) ∈ [-R', R']^k`, so that `R = 2 B R'`
  satisfies `2 B d_ν ν(q_i) ∈ [-R, R]^k`;
* `vbRadix`: `β = 2R + 1`;
* `vbExp`: the exponents `a_i = enc(ν(q_i)) = Σ_j d_ν ν(q_i)_j β^{k-j}`;
* `vbWidth`: a word width holding them.

`vbExp_pack` identifies `a_i` with the packing `pack k d_ν β (ν(q_i))`, and `vbExp_wordFn` shows
that the exponents are computed in polynomial time.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis Finset VectorValuation

/-- **The common denominator** `d_ν`: the product of the `n` denominators read from the code. -/
def vbDen (V : List Bool) (n : ℕ) : ℤ := ∏ l ∈ range n, codeEntry V (2 * l + 1)

/-- **The coordinate number `l` of `d_ν ν`**: its numerator times the other denominators. -/
def vbNum (V : List Bool) (n l : ℕ) : ℤ :=
  codeEntry V (2 * l) * ∏ l' ∈ range n, if l' = l then 1 else codeEntry V (2 * l' + 1)

/-- The digit width `w (n + 1)` for the code width `w`. -/
def vbDigitW (V : List Bool) (n : ℕ) : ℕ := codeWidth V * (n + 1)

/-- **The digit bound** `R' = 2^{w(n+1)}`. -/
def vbBound (V : List Bool) (n : ℕ) : ℤ := 2 ^ vbDigitW V n

/-- **The radix** `β = 2R + 1` with `R = 2 B R'`. -/
def vbRadix (V : List Bool) (n B : ℕ) : ℤ := 2 * (2 * (B : ℤ) * vbBound V n) + 1

/-- **The exponent** `a_i = enc(ν(q_i)) = Σ_{j<k} d_ν ν(q_i)_j β^{k-1-j}`. -/
def vbExp (V : List Bool) (n k B i : ℕ) : ℤ :=
  ∑ j ∈ range k, vbNum V n (i * k + j) * vbRadix V n B ^ (k - 1 - j)

/-- A word width for the exponents. -/
def vbWidth (V : List Bool) (n k B : ℕ) : ℕ :=
  k + vbDigitW V n + k * (vbDigitW V n + B + 3) + 2

/-! ### Bounds -/

/-- The integers of a code are at most `2^w` in absolute value. -/
theorem abs_codeEntry_le (V : List Bool) (l : ℕ) : |codeEntry V l| ≤ 2 ^ codeWidth V := by
  have h := VecVer.abs_wordInt_le (blockOf (codeWidth V) (V.drop (codeWidth V + 1)) l)
  rwa [length_blockOf] at h

/-- A product of `n` integers of absolute value at most `2^e` is at most `2^{en}`. -/
theorem abs_prod_le_two_pow {n e : ℕ} (f : ℕ → ℤ) (hf : ∀ l ∈ range n, |f l| ≤ 2 ^ e) :
    |∏ l ∈ range n, f l| ≤ 2 ^ (e * n) := by
  have hc : ∏ _l ∈ range n, (2 : ℤ) ^ e = 2 ^ (e * n) := by
    rw [Finset.prod_const, Finset.card_range, pow_mul]
  rw [Finset.abs_prod, ← hc]
  exact Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) hf

/-- The digits `d_ν ν(q_i)_j` are bounded by `R'`. -/
theorem abs_vbNum_le (V : List Bool) (n l : ℕ) : |vbNum V n l| ≤ vbBound V n := by
  have hw : (1 : ℤ) ≤ 2 ^ codeWidth V := one_le_pow₀ (by norm_num)
  have hp := abs_prod_le_two_pow (n := n) (e := codeWidth V)
    (fun l' => if l' = l then 1 else codeEntry V (2 * l' + 1)) fun l' _ => by
      split_ifs
      · simpa using hw
      · exact abs_codeEntry_le V _
  rw [vbNum, abs_mul, vbBound, vbDigitW, mul_add, mul_one, pow_add, mul_comm]
  exact mul_le_mul hp (abs_codeEntry_le V _) (abs_nonneg _) (by positivity)

/-- The common denominator is bounded by `R'`. -/
theorem abs_vbDen_le (V : List Bool) (n : ℕ) : |vbDen V n| ≤ vbBound V n := by
  have hp := abs_prod_le_two_pow (n := n) (e := codeWidth V) (fun l => codeEntry V (2 * l + 1))
    fun l _ => abs_codeEntry_le V _
  refine hp.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [vbDigitW]
  exact Nat.mul_le_mul_left _ (Nat.le_succ n)

/-- The radix is at least one. -/
theorem one_le_vbRadix (V : List Bool) (n B : ℕ) : 1 ≤ vbRadix V n B := by
  unfold vbRadix vbBound
  have : (0 : ℤ) ≤ 2 * (B : ℤ) * 2 ^ vbDigitW V n := by positivity
  omega

/-- The radix is at most `2^{w(n+1) + B + 3}`. -/
theorem vbRadix_le (V : List Bool) (n B : ℕ) :
    vbRadix V n B ≤ 2 ^ (vbDigitW V n + B + 3) := by
  unfold vbRadix vbBound
  have hm : (B : ℤ) + 1 ≤ 2 ^ B := by exact_mod_cast Nat.lt_two_pow_self
  have hp : (1 : ℤ) ≤ 2 ^ vbDigitW V n := one_le_pow₀ (by norm_num)
  calc 2 * (2 * (B : ℤ) * 2 ^ vbDigitW V n) + 1 ≤ 4 * ((B : ℤ) + 1) * 2 ^ vbDigitW V n := by
        nlinarith
    _ ≤ 4 * 2 ^ B * 2 ^ vbDigitW V n := by gcongr
    _ = 2 ^ (vbDigitW V n + B + 2) := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ (vbDigitW V n + B + 3) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The exponents fit the word width. -/
theorem fits_vbExp (V : List Bool) (n k B i : ℕ) : Fits (vbWidth V n k B) (vbExp V n k B i) :=
  AnchorPencil.fits_digitSum k (vbDigitW V n) (vbDigitW V n + B + 3) (vbWidth V n k B)
    (fun j => vbNum V n (i * k + j)) (one_le_vbRadix V n B) (vbRadix_le V n B)
    (fun j _ => abs_vbNum_le V n _) (by unfold vbWidth; omega)

/-- The code width is at most the digit width. -/
theorem codeWidth_le_vbDigitW (V : List Bool) (n : ℕ) : codeWidth V ≤ vbDigitW V n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

/-- The digit width is at most the word width. -/
theorem vbDigitW_le_vbWidth (V : List Bool) (n k B : ℕ) : vbDigitW V n ≤ vbWidth V n k B := by
  unfold vbWidth
  omega

/-! ### On the code of `ν` -/

variable {m k : ℕ} (ν : Fin m → Fin k → ℚ)

/-- The denominators of the code are positive. -/
theorem codeEntry_ratCode_den_pos {l : ℕ} (hl : l < m * k) :
    0 < codeEntry (ratCode ν) (2 * l + 1) := by
  obtain ⟨i, j, rfl⟩ := exists_ratIdx hl
  rw [codeEntry_ratCode_den]
  exact_mod_cast (ν i j).den_pos

/-- **`d_ν` is positive.** -/
theorem vbDen_pos : 0 < vbDen (ratCode ν) (m * k) :=
  prod_pos fun _ hl => codeEntry_ratCode_den_pos ν (mem_range.1 hl)

/-- **`d_ν ν(q_i)_j`** is the numerator times the other denominators. -/
theorem vbNum_cast (i : Fin m) (j : Fin k) :
    (vbNum (ratCode ν) (m * k) (i.val * k + j.val) : ℚ) =
      vbDen (ratCode ν) (m * k) * ν i j := by
  set l := i.val * k + j.val with hl'
  have hl : l < m * k := by nlinarith [i.isLt, j.isLt]
  have hi : l ∈ range (m * k) := mem_range.2 hl
  have hprod : (∏ l' ∈ range (m * k),
      if l' = l then (1 : ℤ) else codeEntry (ratCode ν) (2 * l' + 1)) *
        codeEntry (ratCode ν) (2 * l + 1) = vbDen (ratCode ν) (m * k) := by
    rw [vbDen, ← prod_erase_mul _ _ hi,
      ← prod_erase_mul _ (fun l' => codeEntry (ratCode ν) (2 * l' + 1)) hi]
    simp only [↓reduceIte, mul_one]
    exact congrArg (· * _) (prod_congr rfl fun l' hl' => ite_eq_right_of_eq_false _ _
      (eq_false (ne_of_mem_erase hl')))
  rw [hl', codeEntry_ratCode_den] at hprod
  have hden : ((ν i j).den : ℚ) ≠ 0 := by exact_mod_cast (ν i j).den_nz
  rw [← hprod, vbNum, hl', codeEntry_ratCode_num]
  push_cast
  rw [← Rat.num_div_den (ν i j)]
  field_simp
  simp only [Rat.num_div_den]
  ring

/-- **The digits of `d_ν ν(q_i)` lie in `[-R', R']`.** -/
theorem intDigits_vbNum (i : Fin m) :
    IntDigits (vbDen (ratCode ν) (m * k)) (vbBound (ratCode ν) (m * k)) (ν i) := fun j =>
  ⟨vbNum (ratCode ν) (m * k) (i.val * k + j.val), (vbNum_cast ν i j).symm,
    abs_vbNum_le _ _ _⟩

/-- **The exponent `a_i` is `enc(ν(q_i))`**, the packing with `D = d_ν` and radix `β`. -/
theorem vbExp_pack (B : ℕ) (i : Fin m) :
    (vbExp (ratCode ν) (m * k) k B i : ℚ) =
      pack k (vbDen (ratCode ν) (m * k)) (vbRadix (ratCode ν) (m * k) B) (toLex (ν i)) := by
  rw [pack_eq_digitVal (γ := toLex (ν i)) (fun j => vbNum (ratCode ν) (m * k) (i.val * k + j))
      (fun j => (vbNum_cast ν i j).symm), digitVal_ofFn, vbExp,
    ← Fin.sum_univ_eq_sum_range (fun j => vbNum (ratCode ν) (m * k) (i.val * k + j) *
      vbRadix (ratCode ν) (m * k) B ^ (k - 1 - j)) k]

/-! ### Polynomial time -/

variable {Z : List Bool → List Bool} {Nn K Bd I W : List Bool → ℕ}

/-- The digit width is a unary function. -/
theorem vbDigitW_unary (hZ : Z ∈ FP) (hN : UnaryFn Nn) :
    UnaryFn fun q => vbDigitW (Z q) (Nn q) :=
  (codeWidth_unary hZ).mul (hN.add (UnaryFn.const 1))

/-- The word width is a unary function. -/
theorem vbWidth_unary (hZ : Z ∈ FP) (hN : UnaryFn Nn) (hK : UnaryFn K) (hB : UnaryFn Bd) :
    UnaryFn fun q => vbWidth (Z q) (Nn q) (K q) (Bd q) := by
  have hD := vbDigitW_unary hZ hN
  exact ((hK.add hD).add (hK.mul ((hD.add hB).add (UnaryFn.const 3)))).add (UnaryFn.const 2)

variable (hW : UnaryFn W) (hZ : Z ∈ FP) (hN : UnaryFn Nn) (hle : ∀ q, codeWidth (Z q) ≤ W q)
include hW hZ hN hle

/-- **`d_ν` is computed in polynomial time.** -/
theorem vbDen_wordFn : WordFn W fun q => vbDen (Z q) (Nn q) :=
  WordFn.prod hW hN (codeEntry_wordFn hW.lift (mem_FP_comp pairFst_mem_FP hZ)
    (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 1)) fun q => hle (pairFst q))

/-- **The digits `d_ν ν(q_i)_j` are computed in polynomial time.** -/
theorem vbNum_wordFn (hI : UnaryFn I) : WordFn W fun q => vbNum (Z q) (Nn q) (I q) := by
  have hc := codeEntry_wordFn hW.lift (mem_FP_comp pairFst_mem_FP hZ)
    (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 1)) fun q => hle (pairFst q)
  have hf := WordFn.ite (FPPred.eq UnaryFn.index hI.lift) (WordFn.const hW.lift 1) hc
  exact (codeEntry_wordFn hW hZ ((UnaryFn.const 2).mul hI) hle).mul (WordFn.prod hW hN hf)

omit hle in
/-- The radix `β` is computed in polynomial time. -/
theorem vbRadix_wordFn (hB : UnaryFn Bd) : WordFn W fun q => vbRadix (Z q) (Nn q) (Bd q) := by
  have h := ((WordFn.const hW 2).mul (((WordFn.const hW 2).mul (WordFn.ofNat hW hB)).mul_pow
    (vbDigitW_unary hZ hN))).add (WordFn.const hW 1)
  exact h.of_eq fun q => by simp only [vbRadix, vbBound, mul_assoc]

/-- **The exponents `a_i` are computed in polynomial time.** -/
theorem vbExp_wordFn (hK : UnaryFn K) (hB : UnaryFn Bd) (hI : UnaryFn I) :
    WordFn W fun q => vbExp (Z q) (Nn q) (K q) (Bd q) (I q) := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hP := (vbRadix_wordFn hW.lift hZ' hN.lift hB.lift).pow
    ((hK.lift.sub (UnaryFn.const 1)).sub UnaryFn.index)
  have hD := vbNum_wordFn hW.lift hZ' hN.lift (fun q => hle (pairFst q))
    ((hI.lift.mul hK.lift).add UnaryFn.index)
  unfold vbExp
  exact WordFn.sum hW hK (hD.mul hP)

end Counting.VectorBlocks
