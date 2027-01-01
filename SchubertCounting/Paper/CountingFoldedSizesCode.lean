module

public import SchubertCounting.Paper.CountingFoldedSizes
public import SchubertCounting.FPFields.WorkingField
public import Mathlib.Algebra.Order.Floor.Div

/-! # Computing the folded tuple sizes from unary parameters -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming

variable {S L D : List Bool → ℕ}

/-- The relative degree of the working field computed from the binary base degree. -/
def foldedBinaryWorkingDegree (d s l : ℕ) : ℕ :=
  2 ^ Nat.clog 2 ((Nat.clog 2 (foldedStretchLimit s l ^ 2 + 2) + d - 1) / d)

/-- The working degree is positive. -/
theorem foldedBinaryWorkingDegree_pos (d s l : ℕ) : 0 < foldedBinaryWorkingDegree d s l := by
  unfold foldedBinaryWorkingDegree
  positivity

private theorem foldedClog_pow_base {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Nat.clog (2 ^ d) n = (Nat.clog 2 n + d - 1) / d := by
  have h2 : 1 < (2 : ℕ) := by decide
  apply eq_of_forall_ge_iff
  intro x
  rw [Nat.clog_le_iff_le_pow (Nat.one_lt_pow hd.ne' h2), ← pow_mul,
    ← Nat.clog_le_iff_le_pow h2, ← ceilDiv_le_iff_le_mul hd,
    Nat.ceilDiv_eq_add_pred_div]

/-- The binary size calculation gives the shortest working tower. -/
theorem foldedBinaryWorkingDegree_eq {d : ℕ} (hd : 0 < d) (s l : ℕ) :
    foldedBinaryWorkingDegree d s l = foldedWorkingDegree (2 ^ d) s l := by
  unfold foldedBinaryWorkingDegree foldedWorkingDegree
  rw [foldedClog_pow_base hd]

/-- The gap is polynomial-time in unary. -/
theorem foldedGap_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedGap (S z) (L z)) :=
  (((UnaryFn.const 2).mul hL).mul hL).mul hS

/-- The cycle exponent is polynomial-time in unary. -/
theorem foldedCycleExponent_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedCycleExponent (S z) (L z)) :=
  (UnaryFn.const 2).clog ((hS.mul (foldedGap_unary hS hL)).add (UnaryFn.const 1))

/-- The cycle length is polynomial-time in unary. -/
theorem foldedCycle_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedCycle (S z) (L z)) :=
  (UnaryFn.const 2).pow_clog ((hS.mul (foldedGap_unary hS hL)).add (UnaryFn.const 1))

/-- The input count is polynomial-time in unary. -/
theorem foldedInputCount_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedInputCount (S z) (L z)) :=
  (foldedCycle_unary hS hL).sub (foldedGap_unary hS hL)

/-- The stretch limit is polynomial-time in unary. -/
theorem foldedStretchLimit_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedStretchLimit (S z) (L z)) :=
  (foldedInputCount_unary hS hL).add ((hL.add (UnaryFn.const 1)).mul (foldedCycle_unary hS hL))

/-- The orbit exponent is polynomial-time in unary. -/
theorem foldedOrbitExponent_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedOrbitExponent (S z) (L z)) :=
  (UnaryFn.const 2).clog ((hS.mul (foldedCycle_unary hS hL)).add (UnaryFn.const 1))

/-- The orbit count is polynomial-time in unary. -/
theorem foldedOrbitCount_unary (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedOrbitCount (S z) (L z)) :=
  (UnaryFn.const 2).pow_clog ((hS.mul (foldedCycle_unary hS hL)).add (UnaryFn.const 1))

/-- The shortest working tower degree is polynomial-time in unary. -/
theorem foldedBinaryWorkingDegree_unary (hD : UnaryFn D) (hS : UnaryFn S) (hL : UnaryFn L) :
    UnaryFn (fun z => foldedBinaryWorkingDegree (D z) (S z) (L z)) := by
  have hLog := (UnaryFn.const 2).clog
    (((foldedStretchLimit_unary hS hL).pow_const 2).add (UnaryFn.const 2))
  exact (UnaryFn.const 2).pow_clog (((hLog.add hD).sub (UnaryFn.const 1)).div hD)

end Counting
