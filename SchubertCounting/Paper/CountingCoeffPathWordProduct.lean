module

public import SchubertCounting.Paper.CountingCoeffPathProductSpec
public import SchubertCounting.Paper.CountingFPCanonWord

/-!
# Building a path product from its packed factors

A path stores the indices of its original factors. Empty slots choose an identity
system, so all paths in a rank request have the same padded state size. Reversing
the scan order supports the two orientations of path basis search.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming SkewFP CanonFP

/-- The numerical factor slot, with zero denoting padding. -/
def coeffWordSlot (alphabet : ℕ) (word : List Bool) (i : ℕ) : ℕ :=
  uval (blockOf (2 * alphabet + 1) word i)

/-- Select a factor code or the given identity code at a padding slot. -/
def coeffWordFactorS (alphabet : ℕ) (word identity : List Bool) (factor : ℕ → List Bool) (i : ℕ) :
    List Bool :=
  if coeffWordSlot alphabet word i = 0 then identity
  else factor (coeffWordSlot alphabet word i - 1)

/-- A packed path on a uniform padded state space. -/
def coeffPathWordProductS (F : FieldCode) (z initial word identity : List Bool)
    (factor : ℕ → List Bool) (g base m n alphabet d : ℕ) (reverse : Bool) : List Bool :=
  coeffPathProductS F z initial
    (fun i => coeffWordFactorS alphabet word identity factor (if reverse then d - 1 - i else i))
    g base m n d

private theorem coeffWordFactorS_FP {G I : List Bool → ℕ} {W P : List Bool → List Bool}
    {factor : List Bool → ℕ → List Bool}
    (hG : UnaryFn G) (hI : UnaryFn I) (hW : W ∈ FP) (hP : P ∈ FP)
    (hf : ∀ {J : List Bool → ℕ}, UnaryFn J → (fun q => factor q (J q)) ∈ FP) :
    (fun q => coeffWordFactorS (G q) (W q) (P q) (factor q) (I q)) ∈ FP := by
  have hslot := uval_unary (blockOf_mem_FP (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)) hW hI)
  exact FPPred.ite_mem_FP (FPPred.eq hslot (UnaryFn.const 0)) hP
    (hf (hslot.sub (UnaryFn.const 1)))

/-- The path writer is polynomial-time in the padded shapes and the factor-code family. -/
theorem coeffPathWordProductS_FP {F : FieldCode} {Z X W P : List Bool → List Bool}
    {G B M N Alphabet D : List Bool → ℕ} {factor : List Bool → ℕ → List Bool}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hW : W ∈ FP) (hP : P ∈ FP)
    (hG : UnaryFn G) (hB : UnaryFn B) (hM : UnaryFn M) (hN : UnaryFn N)
    (hAlphabet : UnaryFn Alphabet) (hD : UnaryFn D) (reverse : Bool)
    (hf : ∀ {J : List Bool → ℕ}, UnaryFn J → (fun q => factor (pairFst q) (J q)) ∈ FP) :
    (fun q => coeffPathWordProductS F (Z q) (X q) (W q) (P q) (factor q)
      (G q) (B q) (M q) (N q) (Alphabet q) (D q) reverse) ∈ FP := by
  have hIdx : UnaryFn fun q : List Bool =>
      if reverse then D (pairFst q) - 1 - (pairSnd q).length else (pairSnd q).length := by
    cases reverse
    · exact UnaryFn.idx
    · exact (hD.lift.sub (UnaryFn.const 1)).sub UnaryFn.idx
  unfold coeffPathWordProductS
  exact coeffPathProductS_FP hZ hX
    (coeffWordFactorS_FP hAlphabet.lift hIdx (mem_FP_comp pairFst_mem_FP hW)
      (mem_FP_comp pairFst_mem_FP hP) hf) hG hB hM hN hD

end Counting
