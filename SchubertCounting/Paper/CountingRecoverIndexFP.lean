module

public import SchubertCounting.Paper.CountingRecoverDecode
public import SchubertCounting.Paper.CountingMembershipFP

/-!
# The index arithmetic of positions is polynomial-time

The numbers of positions (`Counting.VecVer.PV`), their indices (`Counting.VecVer.prk`), the
indices of the coordinates of (6.18) (`Counting.VecVer.crk`), the radix `R` of (6.18) and the
integer cost `Ω` by index (`Counting.VecVer.omegaI`) are polynomial-time in unary arguments.
-/

@[expose] public section

namespace Counting.VecVer

open Finset Complexity Encodings LinearProgramming

variable {n t k W : List Bool → ℕ}

/-- `N = n (n + 1) / 2`. -/
theorem numLower_tri (n : ℕ) : numLower n = n * (n + 1) / 2 :=
  (Fintype.card_congr (Equiv.refl _)).trans (card_lowerIdx n)

/-- `N` is polynomial-time. -/
theorem numLower_unary (hn : UnaryFn n) : UnaryFn fun z => numLower (n z) :=
  ((hn.mul (hn.add (UnaryFn.const 1))).div (UnaryFn.const 2)).of_eq fun _ =>
    (numLower_tri _).symm

/-- The test of a number of a position. -/
theorem pv_fpPred (hn : UnaryFn n) (ht : UnaryFn t) : FPPred fun z => PV (n z) (t z) :=
  (FPPred.le (ht.mod hn) (ht.div hn)).of_iff fun _ => Iff.rfl

/-- The index of a position is polynomial-time. -/
theorem prk_unary (hn : UnaryFn n) (ht : UnaryFn t) : UnaryFn fun z => prk (n z) (t z) :=
  (UnaryFn.count (hn.mul hn) ((pv_fpPred hn.lift UnaryFn.index).and
    (FPPred.lt UnaryFn.index ht.lift))).of_eq fun z => by
      simp only [prk, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The key of a coordinate is polynomial-time. -/
theorem ckey_unary (hn : UnaryFn n) (ht : UnaryFn t) : UnaryFn fun z => ckey (n z) (t z) :=
  ((((UnaryFn.ite (FPPred.eq (ht.div hn) (ht.mod hn)) (UnaryFn.const 1) (UnaryFn.const 0)).mul
    hn).add (ht.mod hn)).mul hn |>.add ((hn.sub (UnaryFn.const 1)).sub (ht.div hn))).of_eq
      fun _ => rfl

/-- The index of a coordinate is polynomial-time. -/
theorem crk_unary (hn : UnaryFn n) (ht : UnaryFn t) : UnaryFn fun z => crk (n z) (t z) :=
  (UnaryFn.count (hn.mul hn) ((pv_fpPred hn.lift UnaryFn.index).and
    (FPPred.lt (ckey_unary hn.lift UnaryFn.index) (ckey_unary hn.lift ht.lift)))).of_eq
      fun z => by simp only [crk, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The radix `R` of (6.18) is a polynomial-time word. -/
theorem vecRadix_wordFn (hW : UnaryFn W) (hn : UnaryFn n) : WordFn W fun z => vecRadix (n z) :=
  ((WordFn.ofNat hW (((UnaryFn.const 2).mul (numLower_unary hn)).add (UnaryFn.const 1))).pow
    (((UnaryFn.const 2).mul (numLower_unary hn)).add (UnaryFn.const 4))).of_eq fun z => by
      simp only [vecRadix]; push_cast; rfl

/-- `Ω` at a number is a polynomial-time word. -/
theorem omegaP_wordFn (hW : UnaryFn W) (hn : UnaryFn n) (ht : UnaryFn t) :
    WordFn W fun z => omegaP (n z) (t z) := by
  have hb : WordFn (fun y => W (pairFst y)) fun y =>
      if PV (n (pairFst y)) (pairSnd y).length ∧
          (pairSnd y).length % n (pairFst y) = t (pairFst y) % n (pairFst y) ∧
          (pairSnd y).length / n (pairFst y) ≤ t (pairFst y) / n (pairFst y) then
        vecRadix (n (pairFst y)) ^ (numLower (n (pairFst y)) - 1 -
          crk (n (pairFst y)) (pairSnd y).length)
      else 0 :=
    WordFn.ite ((pv_fpPred hn.lift UnaryFn.index).and ((FPPred.eq (UnaryFn.index.mod hn.lift)
      (ht.lift.mod hn.lift)).and (FPPred.le (UnaryFn.index.div hn.lift) (ht.lift.div hn.lift))))
      ((vecRadix_wordFn hW.lift hn.lift).pow (((numLower_unary hn.lift).sub
        (UnaryFn.const 1)).sub (crk_unary hn.lift UnaryFn.index))) (WordFn.zero hW.lift)
  exact (WordFn.sum hW (hn.mul hn) hb).of_eq fun z => rfl

end Counting.VecVer
