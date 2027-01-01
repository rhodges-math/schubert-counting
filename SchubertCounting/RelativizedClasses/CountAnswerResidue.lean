module

public import SchubertCounting.RelativizedClasses.CountAnswerShift

/-! # Binary count answers modulo a power of two -/

@[expose] public section

namespace RelativizedClasses

open Complexity

/-- Keep the prescribed low bits of a count and write them in canonical binary. -/
def residueCountAnswer (digits : List Bool → ℕ) (wire : List Bool) : List Bool :=
  (binValLE ((pairSnd wire).take (digits (pairFst wire)))).bits

/-- A unary polynomial-time cutoff gives a polynomial-time residue computation. -/
theorem residueCountAnswer_mem_FP {digits : List Bool → ℕ} (h : UnaryFn digits) :
    residueCountAnswer digits ∈ FP :=
  Encodings.binaryValue_bits_mem_FP (take_mem_FP pairSnd_mem_FP (h.comp pairFst_mem_FP))

/-- Canonically truncating the binary answer gives its residue modulo the power of two. -/
theorem residueCountAnswer_pair (digits : List Bool → ℕ) (input : List Bool) (answer : ℕ) :
    residueCountAnswer digits (pair input (binaryCountCode answer)) =
      binaryCountCode (answer % 2 ^ digits input) := by
  rw [residueCountAnswer, pairFst_pair, pairSnd_pair, LinearProgramming.binValLE_take,
    LinearProgramming.binValLE_eq_fromBitsLE, fromBitsLE_binaryCountCode]
  rfl

/-- Discard low bits before taking a residue of the resulting binary count. -/
def shiftedResidueCountAnswer (shift digits : List Bool → ℕ) (wire : List Bool) : List Bool :=
  residueCountAnswer digits (pair (pairFst wire) (shiftCountAnswer shift wire))

end RelativizedClasses
