module

public import SchubertCounting.Paper.CountingPrimeCostDigit
public import SchubertCounting.Ellipsoid.StrEuclid

/-! # Computing the integer radix and costs

The scan takes the largest absolute digit together with the determinant magnitude and one.
The cost words read the signed digits in the resulting radix.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming VecVer Finset

/-- The larger of two integers, decided by the sign bit of their difference as a width-`W` word. -/
def maxWord (W : ℕ) (a b : ℤ) : ℤ :=
  if Ellipsoid.negW W (a - b) then b else a

private theorem maxWord_wordFn {W : List Bool → ℕ} {A B : List Bool → ℤ}
    (hA : WordFn W A) (hB : WordFn W B) :
    WordFn W fun q => maxWord (W q) (A q) (B q) :=
  WordFn.ite (Ellipsoid.FPPred.negW (hA.sub hB)) hB hA

/-- The width-`W` absolute value of the weight digit with flat index `k`: coordinate `k % N` of
parameter `k / N`, where `N` is the number of lower positions. -/
noncomputable def digitAbs (y : List Bool) (W k : ℕ) : ℤ :=
  Ellipsoid.absW W (parameterDigit y (k / numLower (nOf y)) (k % numLower (nOf y)))

private theorem digitAbs_wordFn {W : List Bool → ℕ} {Y : List Bool → List Bool}
    {K : List Bool → ℕ} (hW : UnaryFn W) (hY : Y ∈ FP) (hK : UnaryFn K)
    (hWidth : ∀ q, scaledInvWidth (Y q) ≤ W q) :
    WordFn W fun q => digitAbs (Y q) (W q) (K q) := by
  have hN := numLower_unary (nOf_unary hY)
  exact Ellipsoid.WordFn.absW (parameterDigit_wordFn hW hY (hK.div hN) (hK.mod hN) hWidth)

/-- One step of the scan: the word of the larger of the current maximum `s` and the absolute
digit with flat index `k`. -/
noncomputable def digitStep (y : List Bool) (W k : ℕ) (s : List Bool) : List Bool :=
  word W (maxWord W (Ellipsoid.semW W s) (digitAbs y W k))

/-- The starting word of the scan: the larger of one and the determinant magnitude. -/
noncomputable def digitSeed (y : List Bool) (W : ℕ) : List Bool :=
  word W (maxWord W 1 (weightRead y))

/-- The scan over all weight digits from `digitSeed`, keeping the largest value seen. -/
noncomputable def digitLoop (y : List Bool) (W : ℕ) : List Bool :=
  loopN (digitStep y W) (expSize y * numLower (nOf y)) (digitSeed y W)

/-- The largest absolute weight digit, including the determinant magnitude and one. -/
noncomputable def digitMaxRead (y : List Bool) (W : ℕ) : ℤ := wordInt (digitLoop y W)

private theorem digitLoop_length (y : List Bool) (W : ℕ) : (digitLoop y W).length = W :=
  length_loopN (fun _ _ _ => length_word _ _) (length_word _ _) _

/-- The largest digit has a polynomial-time signed word code. -/
theorem digitMaxRead_wordFn {W : List Bool → ℕ} (hW : UnaryFn W)
    (hWidth : ∀ y, scaledInvWidth y ≤ W y) : WordFn W fun y => digitMaxRead y (W y) := by
  let ctx := fun q : List Bool => pairFst (pairFst q)
  let acc := fun q : List Bool => pairSnd (pairFst q)
  have hctx : ctx ∈ FP := ctx₂_mem_FP
  have hacc : acc ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hb := hW.comp hctx
  have hstep : (fun q => digitStep (ctx q) (W (ctx q)) (pairSnd q).length (acc q)) ∈ FP :=
    maxWord_wordFn (Ellipsoid.WordFn.semW hb hacc)
      (digitAbs_wordFn hb hctx UnaryFn.index (fun q => hWidth (ctx q)))
  have hK := (expSize_unary id_mem_FP).mul (numLower_unary (nOf_unary id_mem_FP))
  have hinit : (fun y => digitSeed y (W y)) ∈ FP :=
    maxWord_wordFn (WordFn.const hW 1) (weightRead_wordFn_wide hW hWidth)
  have hloop : (fun y => digitLoop y (W y)) ∈ FP :=
    loopN_mem_FP hstep hinit hK hW (fun _ _ _ _ => length_word _ _) (fun _ => length_word _ _)
  exact Ellipsoid.WordFn.wordInt hW hloop (fun q => (digitLoop_length q (W q)).le)

/-- The number of coordinates in the square, read from the valid keys. -/
noncomputable def costSqSize (y : List Bool) : ℕ := vNum y (vBound y)

/-- The number of coordinates is a polynomial-time unary number. -/
theorem costSqSize_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun q => costSqSize (Y q) := vNum_ufam.at hY (vBound_unary hY)

/-- The comparison range is a polynomial-time unary number. -/
theorem costRange_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun q => costRange (N q) (S q) :=
  ((UnaryFn.const 20).mul (hS.add (UnaryFn.const 1))).mul
    ((hN.add (UnaryFn.const 1)).pow_const 4)

/-- The radix built from the read digit magnitude. -/
noncomputable def radixReadInt (y : List Bool) (W : ℕ) : ℤ :=
  2 * numLower (nOf y) * costRange (nOf y) (costSqSize y) * digitMaxRead y W + 3

/-- The radix has a polynomial-time word code. -/
theorem radixReadInt_wordFn {W : List Bool → ℕ} (hW : UnaryFn W)
    (hWidth : ∀ y, scaledInvWidth y ≤ W y) : WordFn W fun y => radixReadInt y (W y) := by
  have hn := nOf_unary id_mem_FP
  have hs := costSqSize_unary id_mem_FP
  have hN := WordFn.ofNat hW (numLower_unary hn)
  have hL := WordFn.ofNat hW (costRange_unary hn hs)
  exact ((((WordFn.const hW 2).mul hN).mul hL).mul (digitMaxRead_wordFn hW hWidth)).add
    (WordFn.const hW 3)

/-- The scaled parameter cost, read in the radix from its signed weight digits. -/
noncomputable def qCostRead (y : List Bool) (W i : ℕ) : ℤ :=
  ∑ t ∈ range (numLower (nOf y)), parameterDigit y i t *
    radixReadInt y W ^ (numLower (nOf y) - 1 - t)

/-- The scaled position cost, read in the radix from its column-prefix weight. -/
noncomputable def tCostRead (y : List Bool) (W e : ℕ) : ℤ :=
  weightRead y * ∑ t ∈ range (numLower (nOf y)), (stdDigit y e t : ℤ) *
    radixReadInt y W ^ (numLower (nOf y) - 1 - t)

attribute [local irreducible] nOf parameterDigit weightRead expSize

private theorem maxWord_eq {W : ℕ} {a b : ℤ} (h : Fits W (a - b)) :
    maxWord W a b = max a b := by
  simp only [maxWord, Ellipsoid.negW_iff h, sub_neg]
  split_ifs with hlt
  · exact (max_eq_right hlt.le).symm
  · exact (max_eq_left (le_of_not_gt hlt)).symm

/-- The maximum of one, the weight and the absolute digits at the first `k` indices. -/
noncomputable def digitPrefixMax (y : List Bool) (k : ℕ) : ℤ :=
  max 1 (max (weightRead y) (Int.ofNat ((range k).sup fun j =>
    (parameterDigit y (j / numLower (nOf y)) (j % numLower (nOf y))).natAbs)))

private theorem natSup_cast (a b : ℕ) : Int.ofNat (a ⊔ b) = max (Int.ofNat a) (Int.ofNat b) :=
  Nat.cast_max _ _

private theorem digitPrefixMax_succ (y : List Bool) (k : ℕ) :
    digitPrefixMax y (k + 1) = max (digitPrefixMax y k)
      |parameterDigit y (k / numLower (nOf y)) (k % numLower (nOf y))| := by
  simp only [digitPrefixMax, range_add_one, sup_insert, natSup_cast, Int.abs_eq_natAbs]
  simp only [Int.ofNat_eq_natCast]
  ac_rfl

/-- With sufficient signed width, the word scan returns the largest digit magnitude. -/
theorem digitMaxRead_eq (y : List Bool) {W B : ℕ} (hW : B + 3 ≤ W)
    (hw : |weightRead y| ≤ 2 ^ B)
    (hd : ∀ k < expSize y * numLower (nOf y),
      |parameterDigit y (k / numLower (nOf y)) (k % numLower (nOf y))| ≤ 2 ^ B) :
    digitMaxRead y W = digitPrefixMax y (expSize y * numLower (nOf y)) := by
  let K := expSize y * numLower (nOf y)
  have h1 : |(1 : ℤ)| ≤ 2 ^ B := by
    rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  have hfit {a : ℤ} (ha : |a| ≤ 2 ^ B) : Fits W a :=
    fits_of_abs_le_two_pow ha (by omega)
  have hcmp {a b : ℤ} (ha : |a| ≤ 2 ^ B) (hb : |b| ≤ 2 ^ B) : Fits W (a - b) := by
    apply fits_of_abs_le_two_pow (E := B + 1) _ (by omega)
    calc |a - b| ≤ |a| + |b| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
      _ ≤ 2 ^ (B + 1) := by rw [pow_succ]; omega
  have hM (k : ℕ) (hk : k ≤ K) : |digitPrefixMax y k| ≤ 2 ^ B := by
    unfold digitPrefixMax
    rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    apply max_le (by rwa [abs_one] at h1) (max_le ((le_abs_self _).trans hw) ?_)
    have hs : (range k).sup (fun j =>
        (parameterDigit y (j / numLower (nOf y)) (j % numLower (nOf y))).natAbs) ≤ (2 : ℕ) ^ B :=
      Finset.sup_le fun j hj => by
        have h := hd j ((mem_range.mp hj).trans_le hk)
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
    have hpow : Int.ofNat ((2 : ℕ) ^ B) = (2 : ℤ) ^ B := Nat.cast_pow 2 B
    rw [← hpow]
    exact Int.ofNat_le.mpr hs
  have he : ∀ k ≤ K, loopN (digitStep y W) k (digitSeed y W) = word W (digitPrefixMax y k) := by
    intro k hk
    induction k with
    | zero =>
      rw [loopN, digitSeed, maxWord_eq (hcmp h1 hw)]
      simp only [digitPrefixMax, range_zero, sup_empty]
      change word W (max 1 (weightRead y)) = word W (max 1 (max (weightRead y) 0))
      congr 1
      omega
    | succ k ih =>
      have hk' : k < K := by omega
      have hD := hd k hk'
      rw [loopN_succ, ih hk'.le, digitStep, Ellipsoid.semW_word (hfit (hM k hk'.le)),
        digitAbs, Ellipsoid.absW_eq (hfit hD), maxWord_eq (hcmp (hM k hk'.le) (by rwa [abs_abs])),
        ← digitPrefixMax_succ]
  unfold digitMaxRead digitLoop
  rw [he K le_rfl, wordInt_word (hfit (hM K le_rfl))]

end Counting.PrimeChart
