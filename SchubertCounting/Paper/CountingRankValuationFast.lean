module

public import SchubertCounting.Paper.CountingRankValuationDigits
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Control.Applicative

/-! # Horner evaluation of a certified bounded valuation row -/

@[expose] public section

namespace Counting.RankExample.ValuationDigits

/-- One step of the base-8192 evaluation: add the digit `x` times the current power to the value
and multiply the power by 8192. -/
def hornerStep (x : ℤ) (state : ℤ × ℤ) : ℤ × ℤ :=
  (x * state.2 + state.1, 8192 * state.2)

/-- Evaluate the signed digits by multiplying once per position. -/
def readValuationFast {d : ℕ} (row : Fin d → ℤ) : ℤ :=
  ((List.ofFn row).foldr hornerStep (0, 1)).1

private theorem foldr_horner {d : ℕ} (row : Fin d → ℤ) :
    (List.ofFn row).foldr hornerStep (0, 1) =
      (readValuation row, (8192 : ℤ) ^ d) := by
  induction d with
  | zero =>
    simp only [List.ofFn_zero, List.foldr_nil, pow_zero, Prod.mk.injEq, and_true]
    simp [readValuation]
  | succ d ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => row i.succ)]
    have h₀ : valuationPlace (0 : Fin (d + 1)) = d := by
      simp only [valuationPlace, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have hS (j : Fin d) : valuationPlace j.succ = valuationPlace j := by
      simp only [valuationPlace, Fin.val_succ, Nat.add_sub_cancel]
      have hj := j.isLt
      omega
    refine Prod.ext ?_ ?_
    · change row 0 * (8192 : ℤ) ^ d + readValuation (fun j : Fin d => row j.succ) = _
      conv_rhs => rw [readValuation, Fin.sum_univ_succ]
      rw [h₀, readValuation]
      apply congrArg (fun x : ℤ => row 0 * 8192 ^ d + x)
      exact Finset.sum_congr rfl fun i _ => by rw [hS]
    · change 8192 * (8192 : ℤ) ^ d = 8192 ^ (d + 1)
      rw [pow_succ']

/-- Horner evaluation preserves the exact word reading used in the lexicographic proof. -/
theorem readValuationFast_eq {d : ℕ} (row : Fin d → ℤ) :
    readValuationFast row = readValuation row :=
  congrArg Prod.fst (foldr_horner row)

end Counting.RankExample.ValuationDigits
