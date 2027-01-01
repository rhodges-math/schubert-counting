module

public import SchubertCounting.Paper.CountingPrimeCostRadixEq
public import SchubertCounting.Paper.CountingPrimeCostOrder
public import SchubertCounting.Paper.CountingPrimeCostLabel
public import SchubertCounting.Paper.CountingVectorPackingOrder

/-!
# The packed costs of Corollary 6.13, in polynomial time

For the valuations `W_i = Val_ω(L)_i` of the Deodhar parameters and the basis vectors `ω_e`, with
`D = δ` the label weight, we read `λ(W_i)` and `λ(ω_e)` in polynomial time, with the radix
`β = 2T + 1`, `T = 2 s h² R`. Here `R = 2^{b(n)}` is the a priori bound on the digits of `D W_i`
used by the label readers.

* `radixOf`: `β` from `n` and `m = s h²`.
* `costRead`, `posRead`: `λ(W_i)` and `λ(ω_e)`.
* `costRead_wordFn`, `posRead_wordFn`: the readings are written in polynomial time as words of
  a given width.
-/

@[expose] public section

namespace Counting.AnchorPencil

open Complexity LinearProgramming PrimeChart VectorValuation VecVer Finset

/-- The digit bound `R = 2^{b(n)}`. -/
noncomputable def digitBoundOf (y : List Bool) : ℤ := 2 ^ digitBits (nOf y)

/-- **The radix** `β = 2T + 1` with `T = 2 m R` and `m = s h²`. -/
noncomputable def radixOf (y : List Bool) (m : ℕ) : ℤ := 2 * (2 * (m : ℤ) * digitBoundOf y) + 1

/-- **The packed cost** `λ(W_i) = ∑_t D W_{i,t} β^{N-1-t}` of the `i`th parameter. -/
noncomputable def costRead (y : List Bool) (m i : ℕ) : ℤ :=
  ∑ t ∈ range (numLower (nOf y)), parameterDigit y i t * radixOf y m ^ (numLower (nOf y) - 1 - t)

/-- **The packed basis vector** `λ(ω_e) = ∑_t D ω_{e,t} β^{N-1-t}`. -/
noncomputable def posRead (y : List Bool) (m e : ℕ) : ℤ :=
  weightRead y * ∑ t ∈ range (numLower (nOf y)), (stdDigit y e t : ℤ) *
    radixOf y m ^ (numLower (nOf y) - 1 - t)

/-- A word width for the packed costs. -/
noncomputable def costWidth (y : List Bool) (m : ℕ) : ℕ :=
  digitBits (nOf y) + numLower (nOf y) * (digitBits (nOf y) + m + 3) + numLower (nOf y) + 2 +
    scaledInvWidth y

variable {W I M : List Bool → ℕ} {Y : List Bool → List Bool}

/-- The number of digit bits is a polynomial-time unary function. -/
theorem digitBits_unary (hY : Y ∈ FP) : UnaryFn fun q => digitBits (nOf (Y q)) := by
  have hN := numLower_unary (nOf_unary hY)
  exact (UnaryFn.const 1).add ((hN.add (UnaryFn.const 1)).mul
    (((UnaryFn.const 2).mul hN).add (UnaryFn.const 1)))

/-- The word width of the packed costs is a polynomial-time unary function. -/
theorem costWidth_unary (hY : Y ∈ FP) (hM : UnaryFn M) :
    UnaryFn fun q => costWidth (Y q) (M q) := by
  have hN := numLower_unary (nOf_unary hY)
  have hB := digitBits_unary hY
  exact (((hB.add (hN.mul ((hB.add hM).add (UnaryFn.const 3)))).add hN).add
    (UnaryFn.const 2)).add (scaledInvWidth_unary hY)

/-- The radix `β` is written in polynomial time as a word of width `W`. -/
theorem radixOf_wordFn (hW : UnaryFn W) (hY : Y ∈ FP) (hM : UnaryFn M) :
    WordFn W fun q => radixOf (Y q) (M q) := by
  have h := ((WordFn.const hW 2).mul (((WordFn.const hW 2).mul (WordFn.ofNat hW hM)).mul_pow
    (digitBits_unary hY))).add (WordFn.const hW 1)
  exact h.of_eq fun q => by simp only [radixOf, digitBoundOf, mul_assoc]

/-- The packed cost `λ(W_i)` is written in polynomial time as a word of width `W`. -/
theorem costRead_wordFn (hW : UnaryFn W) (hWidth : ∀ q, scaledInvWidth (Y q) ≤ W q)
    (hY : Y ∈ FP) (hM : UnaryFn M) (hi : UnaryFn I) :
    WordFn W fun q => costRead (Y q) (M q) (I q) := by
  have hY' := fst_comp hY
  have hN := numLower_unary (nOf_unary hY)
  have hP := (radixOf_wordFn hW.lift hY' hM.lift).pow
    ((hN.lift.sub (UnaryFn.const 1)).sub UnaryFn.index)
  have hD := parameterDigit_wordFn hW.lift hY' hi.lift UnaryFn.index
    (fun q => hWidth (pairFst q))
  exact WordFn.sum hW hN (hD.mul hP)

/-- The packed basis vector `λ(ω_e)` is written in polynomial time as a word of width `W`. -/
theorem posRead_wordFn (hW : UnaryFn W) (hWidth : ∀ q, scaledInvWidth (Y q) ≤ W q)
    (hY : Y ∈ FP) (hM : UnaryFn M) (he : UnaryFn I) :
    WordFn W fun q => posRead (Y q) (M q) (I q) := by
  have hY' := fst_comp hY
  have hN := numLower_unary (nOf_unary hY)
  have hP := (radixOf_wordFn hW.lift hY' hM.lift).pow
    ((hN.lift.sub (UnaryFn.const 1)).sub UnaryFn.index)
  have hD := WordFn.ofNat hW.lift (stdDigit_unary hY' he.lift UnaryFn.index)
  have hw : WordFn W fun q => weightRead (Y q) :=
    (Ellipsoid.WordFn.wordInt hW (weightRead_wordFn.comp hY)
      (fun q => by rw [length_word]; exact hWidth q)).of_eq
      fun q => wordInt_word (weightRead_fits (Y q))
  exact hw.mul (WordFn.sum hW hN (hD.mul hP))

end Counting.AnchorPencil
