module

public import SchubertCounting.LinearProgramming.Words.Basic

/-! # Signed determinant-order input and output words -/

@[expose] public section

namespace Counting.OrderDigitPort

open Complexity LinearProgramming

/-- The unary dimensions followed by the coefficient table and the letter cost words. -/
def input (s g₁ g₂ W : ℕ) (coefficients costs : List Bool) : List Bool :=
  pair (pair (List.replicate s true) (pair (List.replicate g₁ true)
    (pair (List.replicate g₂ true) (List.replicate W true)))) (pair coefficients costs)

/-- Size of the square matrix. -/
def size (z : List Bool) : ℕ := (pairFst (pairFst z)).length

/-- Number of letters in the first group. -/
def firstLetters (z : List Bool) : ℕ := (pairFst (pairSnd (pairFst z))).length

/-- Number of letters in the second group. -/
def secondLetters (z : List Bool) : ℕ := (pairFst (pairSnd (pairSnd (pairFst z)))).length

/-- Common signed word width of the costs. -/
def costWidth (z : List Bool) : ℕ := (pairSnd (pairSnd (pairSnd (pairFst z)))).length

/-- Constant coefficient followed by the first-group and second-group matrix coefficients. -/
def coefficientTable (z : List Bool) : List Bool := pairFst (pairSnd z)

/-- The exact signed cost words in the same letter order as the coefficients. -/
def costWords (z : List Bool) : List Bool := pairSnd (pairSnd z)

/-- All six fields read back from the common determinant-order input. -/
theorem input_readback (s g₁ g₂ W : ℕ) (C A : List Bool) :
    let z := input s g₁ g₂ W C A
    size z = s ∧ firstLetters z = g₁ ∧ secondLetters z = g₂ ∧ costWidth z = W ∧
      coefficientTable z = C ∧ costWords z = A := by
  simp [input, size, firstLetters, secondLetters, costWidth, coefficientTable, costWords]

/-- Width common to all finite determinant orders for these dimensions. -/
def outputWidth (s W : ℕ) : ℕ := W + s + 3

/-- The singular answer has a false flag and a zero word. A finite answer uses a true flag. -/
def output (s W : ℕ) (d : Option ℤ) : List Bool :=
  pair [d.isSome] (word (outputWidth s W) (d.getD 0))

/-- Read a finite answer at its represented width and interpret the false flag as singular. -/
def readOutput (z : List Bool) : Option ℤ :=
  if (pairFst z).headD false then some (wordInt (pairSnd z)) else none

/-- Packed signed answers read back exactly whenever the finite order fits. -/
theorem output_readback {s W : ℕ} (d : Option ℤ) (h : ∀ e ∈ d, Fits (outputWidth s W) e) :
    readOutput (output s W d) = d := by
  cases d with
  | none => simp [readOutput, output]
  | some d => simp [readOutput, output, wordInt_word (h d rfl)]

end Counting.OrderDigitPort
