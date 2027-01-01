module

public import SchubertCounting.LinearProgramming.Words.Div
public import SchubertCounting.LinearProgramming.Vectors.Blocks

/-!
# Integer operations with word semantics

A polynomial-time program on words of width `W` computes ring operations exactly modulo `2^W`,
but division, comparison and reading back need the operands to fit their words. To keep the
running-time argument independent of such bounds, this file defines the integers computed by
these word programs (`Ellipsoid.semW`, `Ellipsoid.tdivW`, `Ellipsoid.fdivW`, `Ellipsoid.negW`):
they are polynomial-time as words of width `W` for all inputs, and they agree with the integer
operations whenever the operands fit.

## Main definitions

* `Ellipsoid.semW W s`: the integer of the string `s` cut or padded to width `W`.
* `Ellipsoid.rdW W x t`: the integer of block `t` of `x`.
* `Ellipsoid.tdivW`, `Ellipsoid.fdivW`: truncated and floor division of words.
* `Ellipsoid.negW W a`: the sign bit of the word of `a`.

## Main results

* `Ellipsoid.WordFn.semW`, `Ellipsoid.WordFn.tdivW`, `Ellipsoid.WordFn.fdivW`,
  `Ellipsoid.FPPred.negW`, `Ellipsoid.WordFn.wordInt`: polynomial time without bounds.
* `Ellipsoid.tdivW_eq`, `Ellipsoid.fdivW_eq`, `Ellipsoid.negW_iff`, `Ellipsoid.rdW_vecStr`:
  agreement for operands that fit.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming

/-- A string of length `W` is the word of the integer it stands for. -/
theorem word_wordInt {W : ℕ} {x : List Bool} (h : x.length = W) : word W (wordInt x) = x := by
  symm
  rw [eq_word_iff]
  refine ⟨h, ?_⟩
  rw [Int.modEq_iff_dvd, wordInt, h]
  split_ifs
  · exact ⟨-1, by ring⟩
  · exact ⟨0, by ring⟩

/-- The integer of the string `s` cut or padded to width `W`. -/
def semW (W : ℕ) (s : List Bool) : ℤ := wordInt (fitTo W s)

/-- The integer of block `t` of width `W` of `x`. -/
def rdW (W : ℕ) (x : List Bool) (t : ℕ) : ℤ := wordInt (blockOf W x t)

variable {W : List Bool → ℕ}

/-- Cutting or padding a polynomial-time string gives a polynomial-time word. -/
theorem WordFn.semW (hW : UnaryFn W) {S : List Bool → List Bool} (hS : S ∈ FP) :
    WordFn W fun z => Ellipsoid.semW (W z) (S z) :=
  mem_FP_of_eq (fitTo_mem_FP hW hS) fun _ => (word_wordInt (length_fitTo _ _)).symm

/-- The integer of the word of a fitting integer. -/
theorem semW_word {W : ℕ} {a : ℤ} (h : Fits W a) : Ellipsoid.semW W (word W a) = a := by
  rw [Ellipsoid.semW, fitTo_word, wordInt_word h]

/-- Reading a block is polynomial-time. -/
theorem WordFn.rdW (hW : UnaryFn W) {X : List Bool → List Bool} (hX : X ∈ FP)
    {I : List Bool → ℕ} (hI : UnaryFn I) : WordFn W fun z => Ellipsoid.rdW (W z) (X z) (I z) :=
  mem_FP_of_eq (blockOf_mem_FP hW hX hI) fun _ => (word_wordInt (length_blockOf _ _ _)).symm

/-- Reading a stored vector entry that fits. -/
theorem rdW_vecStr {W ℓ i : ℕ} {f : ℕ → ℤ} (hi : i < ℓ) (hf : Fits W (f i)) :
    Ellipsoid.rdW W (vecStr W f ℓ) i = f i := by
  rw [Ellipsoid.rdW, blockOf_vecStr hi, wordInt_word hf]

/-- The sign bit of the word of `a`. -/
def negW (W : ℕ) (a : ℤ) : Prop := msb (word W a) = true

/-- The sign bit test is decidable. -/
instance (W : ℕ) (a : ℤ) : Decidable (negW W a) := inferInstanceAs (Decidable (_ = _))

/-- The sign bit test is polynomial-time. -/
theorem FPPred.negW {v : List Bool → ℤ} (hv : WordFn W v) :
    FPPred fun z => Ellipsoid.negW (W z) (v z) :=
  FPPred.of_flag (msb_mem_FP hv)

/-- The sign bit of a fitting integer is its sign. -/
theorem negW_iff {W : ℕ} {a : ℤ} (h : Fits W a) : Ellipsoid.negW W a ↔ a < 0 := by
  rw [Ellipsoid.negW, msb_word h, decide_eq_true_iff]

/-- Truncated division of words. -/
def tdivW (W : ℕ) (a b : ℤ) : ℤ := Ellipsoid.semW W (wtdiv (word W a) (word W b))

/-- Truncated division of words is polynomial-time. -/
theorem WordFn.tdivW {v w : List Bool → ℤ} (hv : WordFn W v) (hw : WordFn W w) :
    WordFn W fun z => Ellipsoid.tdivW (W z) (v z) (w z) :=
  WordFn.semW hv.width (wtdiv_mem_FP hv hw)

/-- Truncated quotients are at most the dividend. -/
theorem abs_tdiv_le (a b : ℤ) : |a.tdiv b| ≤ |a| := by
  have h : (a.tdiv b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast h

/-- Truncated division of fitting words. -/
theorem tdivW_eq {W : ℕ} {a b : ℤ} (ha : Fits W a) (hb : Fits W b) (hb0 : b ≠ 0) :
    Ellipsoid.tdivW W a b = a.tdiv b := by
  rw [Ellipsoid.tdivW, wtdiv_word ha hb hb0, semW_word ((abs_tdiv_le a b).trans_lt ha)]

/-- Floor division of words: the truncated quotient, lowered by one when the remainder is
negative. -/
def fdivW (W : ℕ) (a b : ℤ) : ℤ :=
  if Ellipsoid.negW W (a - b * Ellipsoid.tdivW W a b) then Ellipsoid.tdivW W a b - 1
  else Ellipsoid.tdivW W a b

/-- Floor division of words is polynomial-time. -/
theorem WordFn.fdivW {v w : List Bool → ℤ} (hv : WordFn W v) (hw : WordFn W w) :
    WordFn W fun z => Ellipsoid.fdivW (W z) (v z) (w z) := by
  have hq := WordFn.tdivW hv hw
  exact WordFn.ite (FPPred.negW (hv.sub (hw.mul hq))) (hq.sub (WordFn.const hv.width 1)) hq

/-- Floor division of fitting words by a positive divisor. -/
theorem fdivW_eq {W : ℕ} {a b : ℤ} (ha : Fits W a) (hb : Fits W b) (hb0 : 0 < b) :
    Ellipsoid.fdivW W a b = a / b := by
  have hq := tdivW_eq ha hb hb0.ne'
  have hr : a - b * a.tdiv b = a.tmod b := by rw [Int.tmod_def]
  have hrf : Fits W (a.tmod b) := fits_tmod ha
  rw [Ellipsoid.fdivW, hq, hr]
  simp only [negW_iff hrf]
  have hlt1 := Int.tmod_lt_of_pos a hb0
  have hlt2 := Int.lt_tmod_of_pos a hb0
  have hsum : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b
  split_ifs with hneg
  · symm
    exact ((Int.ediv_emod_unique (r := a.tmod b + b) hb0).mpr
      ⟨by linarith, by linarith, by linarith⟩).1
  · symm
    exact ((Int.ediv_emod_unique (r := a.tmod b) hb0).mpr
      ⟨by linarith, by omega, hlt1⟩).1

/-- **Sign extension.** The integer of a string of length at most `W` as a word of width `W`. -/
theorem WordFn.wordInt {X : List Bool → List Bool} (hW : UnaryFn W) (hX : X ∈ FP)
    (hlen : ∀ z, (X z).length ≤ W z) : WordFn W fun z => LinearProgramming.wordInt (X z) := by
  have hb : WordFn W fun z => (binValLE (X z) : ℤ) :=
    mem_FP_of_eq (fitTo_mem_FP hW hX) fun z => fitTo_unsigned_word _ _ (hlen z)
  have hp : WordFn W fun z => (1 : ℤ) * 2 ^ (X z).length :=
    (WordFn.const hW 1).mul_pow (UnaryFn.length hX)
  have hm : FPPred fun z => msb (X z) = true := FPPred.of_flag (msb_mem_FP hX)
  refine (WordFn.ite hm (hb.sub hp) hb).of_eq fun z => ?_
  rw [LinearProgramming.wordInt]
  split_ifs <;> simp_all

end Ellipsoid
