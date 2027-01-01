module

public import SchubertCounting.Paper.CountingFPOptDigitLoopExp

/-! # The signed order remains within a common word width -/

@[expose] public section

namespace Counting

open OptFP LinearProgramming

/-- The order after t steps has magnitude at most 2s(2^t − 1). -/
theorem sampleDigit_order_bound (s t : ℕ) (b e : ℕ → ℤ) (h0 : b 0 = 0)
    (hStep : ∀ j < t, b (j + 1) = 2 * b j + e j) (hDigit : ∀ j < t, |e j| ≤ 2 * (s : ℤ)) :
    |b t| ≤ (2 * (s : ℤ)) * ((2 : ℤ) ^ t - 1) := by
  have h : ∀ j ≤ t, |b j| ≤ basisExpBound (2 * s) j := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have hlt : j < t := Nat.lt_of_succ_le hj
      rw [hStep j hlt]
      have hb : |e j| + |(0 : ℤ)| ≤ ((2 * s : ℕ) : ℤ) := by
        simpa only [abs_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat] using hDigit j hlt
      simpa only [add_zero] using basisExpBound_step (ih hlt.le) hb
  simpa only [basisExpBound, Nat.cast_mul, Nat.cast_ofNat] using h t le_rfl

end Counting
