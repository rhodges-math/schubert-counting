module

public import SchubertCounting.Paper.CountingRankValuationFast

/-! # Streaming the base-eight valuation data into signed valuation readings -/

@[expose] public section

namespace Counting.RankExample.ValuationDigits

open scoped BigOperators

/-- Append the first `d` base-eight digits of `word`, least significant first and each lowered by
three, to `value` as further digits in base 8192. -/
def readBaseEightLoop : ℕ → ℕ → ℤ → ℤ
  | 0, _, value => value
  | d + 1, word, value =>
      readBaseEightLoop d (word / 8) (8192 * value + (word % 8 : ℕ) - 3)

/-- Read the first `d` base-eight digits, least significant first, as signed
valuation digits in decreasing powers of 8192. -/
def readBaseEight (d word : ℕ) : ℤ := readBaseEightLoop d word 0

private theorem readBaseEightLoop_eq (d word : ℕ) (value : ℤ) :
    readBaseEightLoop d word value =
      (8192 : ℤ) ^ d * value +
        readValuation (fun j : Fin d => ((word / 8 ^ j.val % 8 : ℕ) : ℤ) - 3) := by
  induction d generalizing word value with
  | zero => simp [readBaseEightLoop, readValuation]
  | succ d ih =>
    rw [readBaseEightLoop, ih]
    have hHead : valuationPlace (0 : Fin (d + 1)) = d := by
      simp [valuationPlace]
    have hTail (j : Fin d) : valuationPlace j.succ = valuationPlace j := by
      simp only [valuationPlace, Fin.val_succ, Nat.add_sub_cancel]
      have hj := j.isLt
      omega
    have hSplit :
        readValuation (fun j : Fin (d + 1) => ((word / 8 ^ j.val % 8 : ℕ) : ℤ) - 3) =
          (((word % 8 : ℕ) : ℤ) - 3) * (8192 : ℤ) ^ d +
            readValuation (fun j : Fin d => (((word / 8) / 8 ^ j.val % 8 : ℕ) : ℤ) - 3) := by
      conv_lhs => rw [readValuation, Fin.sum_univ_succ]
      simp only [hHead, Fin.val_zero, pow_zero, Nat.div_one]
      congr 1
      rw [readValuation]
      apply Finset.sum_congr rfl
      intro j _
      rw [hTail]
      simp only [Fin.val_succ, Nat.div_div_eq_div_mul]
      rw [pow_succ']
    rw [hSplit, pow_succ']
    ring

/-- The streaming calculation agrees with the signed valuation of the decoded row. -/
theorem readBaseEight_eq (d word : ℕ) :
    readBaseEight d word =
      readValuation (fun j : Fin d => ((word / 8 ^ j.val % 8 : ℕ) : ℤ) - 3) := by
  simp only [readBaseEight, readBaseEightLoop_eq, mul_zero, zero_add]

end Counting.RankExample.ValuationDigits
