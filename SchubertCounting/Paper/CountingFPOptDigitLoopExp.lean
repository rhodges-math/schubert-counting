module

public import SchubertCounting.Paper.CountingFPOptWindowFinishSpec

/-!
# A uniform width for the digit exponents

A digit step doubles the old exponent and adds the common shift and the window pivot
order. A uniform bound for the two additions yields a signed word width for the
entire cost iteration.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity LinearProgramming

/-- The bound after `t` digit steps when the signed corrections have magnitude at most `B`. -/
def basisExpBound (B t : ℕ) : ℤ := (B : ℤ) * ((2 : ℤ) ^ t - 1)

/-- The exponent bound at the zero prefix is zero. -/
@[simp] theorem basisExpBound_zero (B : ℕ) : basisExpBound B 0 = 0 := by
  simp [basisExpBound]

/-- The next bound doubles the preceding bound and adds the correction budget. -/
theorem basisExpBound_succ (B t : ℕ) : basisExpBound B (t + 1) = 2 * basisExpBound B t + B := by
  simp only [basisExpBound, pow_succ]
  ring

/-- A common word width for every prefix of the signed costs. -/
def basisExpWidth (W B : ℕ) : ℕ := W + B + 3

/-- The uniform bound is preserved by a doubling, common shift and pivot correction. -/
theorem basisExpBound_step {B t : ℕ} {d q dt : ℤ} (hd : |d| ≤ basisExpBound B t)
    (hChange : |q| + |dt| ≤ B) :
    |2 * d + q + dt| ≤ basisExpBound B (t + 1) := by
  have h₁ : |2 * d + q + dt| ≤ |2 * d + q| + |dt| := abs_add_le (2 * d + q) dt
  have h₂ : |2 * d + q| ≤ 2 * |d| + |q| := by
    have h := abs_add_le (2 * d) q
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at h
    exact h
  rw [basisExpBound_succ]
  linarith only [h₁, h₂, hd, hChange]

/-- A value obeying the recurrence bound is decoded exactly from the common word width. -/
theorem basisExpBound_fits {B W t : ℕ} {c : ℤ} (ht : t ≤ W) (hc : |c| ≤ basisExpBound B t) :
    Fits (basisExpWidth W B) c := by
  have hB : (B : ℤ) < (2 : ℤ) ^ B := by exact_mod_cast B.lt_two_pow_self
  rw [Fits]
  calc
    |c| ≤ basisExpBound B t := hc
    _ ≤ (B : ℤ) * (2 : ℤ) ^ t :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by decide)) (by positivity)
    _ < (2 : ℤ) ^ B * 2 ^ t := mul_lt_mul_of_pos_right hB (by positivity)
    _ = (2 : ℤ) ^ (B + t) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (basisExpWidth W B - 1) :=
      pow_le_pow_right₀ (by decide) (by unfold basisExpWidth; omega)

end Counting.OptFP
