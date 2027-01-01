module

public import SchubertCounting.Paper.CountingProbePairCodeInit
public import SchubertCounting.Paper.CountingFixedJoinDigitLoopCode
public import SchubertCounting.Paper.CountingFixedJoinDetBinaryCode

/-!
# The run of the proof of Theorem 6.12 for one block

From the initial window of a nonzero block (order `0`, the block at `π^0`), the proof of
Theorem 6.12 performs one sign iteration (`ε_0 = 1`, `ε_i = 0` exactly for `a_i < 0`) and `j`
digit iterations (`ε_0 = 0`, `ε_i` the digit of `a_i`, of `2^j + a_i` for negative `a_i`, the
most significant first), each with both list updates.

* `tblFlag`: the bits of iteration `t` for a list with `m` letters and exponents `a`.
* `tblRun`: the order and the window after the `j + 1` iterations.
* `runStepS`, `runS`: the same on codes, with the exponents read from words of width `W`
  (`j = W`) and the state `word U d ++ window` of fixed length.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

/-- **The bits of iteration `t`** for a list with `m` letters and exponents `a`: `ε_0 = [t = 0]`;
for `t = 0`, `ε_{i+1} = [a_i ≥ 0]`; for `t ≥ 1`, `ε_{i+1}` is the digit `t - 1` of the `j`-digit
expansion of `a_i`; `false` past the letters. -/
def tblFlag (m j t : ℕ) (a : ℕ → ℤ) (i : ℕ) : Bool :=
  if m < i then false
  else if i = 0 then decide (t = 0)
  else if t = 0 then decide (0 ≤ a (i - 1)) else signedOrderBit j (t - 1) (a (i - 1))

section Math

variable {K : Type} [Field K] [DecidableEq K]

/-- **The run for one block** (proof of Theorem 6.12): from order `0` and the initial window of
the block `B` with `6b` coefficients, the sign iteration and `j` digit iterations. -/
def tblRun (hX hY b j : ℕ) {mX mY p q : ℕ} (SX : Fin mX → Matrix (Fin p) (Fin p) K)
    (SY : Fin mY → Matrix (Fin q) (Fin q) K) (aX aY : ℕ → ℤ)
    (B : Matrix (Fin p × Fin q) (Fin p × Fin q) K) :
    ℤ × Matrix (Fin (p * q) × Fin (6 * b)) (Fin (p * q)) K :=
  loopN (fun t st => tblIter b (decide (t = 0)) (tblStepY hY b p q SY (tblFlag mY j t aY))
    (tblStepX hX b q SX (tblFlag mX j t aX)) st) (j + 1) (0, initWindow B (6 * b))

end Math

section Code

variable (F : FieldCode)

/-- The bits of iteration `t` on codes, from the word `C` of `m` exponents of width `W`. -/
def runFlagsS (C : List Bool) (m W t : ℕ) : List Bool :=
  joinDigitFlagsS (productDetCostExtendS C W 0 m) (W + 1) (t - 1) m (decide (t = 0))

/-- The length of a coded state: the order word and the window of `6b` coefficients. -/
def runStateLen (z : List Bool) (U b n : ℕ) : ℕ := U + n * (6 * b) * n * F.w z

/-- **One iteration on codes**, fitted to the length of a state. -/
def runStepS (z SX SY CX CY : List Bool) (mX mY hX hY b p q U W t : ℕ) (st : List Bool) :
    List Bool :=
  fitTo (runStateLen F z U b (p * q)) (tblIterS F z SX SY (runFlagsS CX mX W t)
    (runFlagsS CY mY W t) st mX mY hX hY b p q U (decide (t = 0)))

/-- **The run for one block on codes**: `W + 1` iterations from order `0` and the initial
window of the block `(r, c)` of the coded inverse `X` of size `s p q`. -/
def runS (z SX SY CX CY X : List Bool) (mX mY hX hY b p q U W s r c : ℕ) : List Bool :=
  loopN (runStepS F z SX SY CX CY mX mY hX hY b p q U W) (W + 1)
    (word U 0 ++ initWindowS F z X s p q (6 * b) r c)

end Code

end Counting.ProbePair
