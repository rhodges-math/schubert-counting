module

public import SchubertCounting.Paper.CountingCoeffPathBasisScan

/-!
# Seeds and valid extensions for the path scan

The last factor has the sentinel coefficient index and records the initial
inverse block. Earlier factors may use any coefficient and any inverse block.
The same encoding applies to both orientations of the scan.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming SkewFields SkewFP CanonFP OptFP

/-- Path alphabet size using both copy indices of each factor. -/
def coeffPathAlphabet (h copies : ℕ) : ℕ := (h + 2) * (copies * copies)

/-- Smallest index of an inverse block with no coefficient on its right. -/
def coeffPathTerminal (h copies : ℕ) : ℕ := (h + 1) * (copies * copies)

/-- Each seed is a word consisting of just its terminal inverse block. -/
def coeffPathSeedS (h copies depth index : ℕ) : List Bool :=
  let g := coeffPathAlphabet h copies
  (List.range depth).flatMap fun i =>
    ucode (2 * g + 1) (if i = 0 then coeffPathTerminal h copies + index + 1 else 0)

/-- Reject empty paths and reserve the terminal factor for the end of the word. -/
def coeffPathValid (h copies depth : ℕ) (word : List Bool) : Prop :=
  let g := coeffPathAlphabet h copies
  let n := wlenS g depth word
  let begin := coeffPathTerminal h copies
  let last := slotS g word (n - 1) - 1
  0 < n ∧ begin ≤ last ∧ last < g ∧
    ∀ i < n - 1, slotS g word i - 1 < begin

/-- Validity of a coded path word is decidable. -/
instance (h copies depth : ℕ) (word : List Bool) :
    Decidable (coeffPathValid h copies depth word) := by
  unfold coeffPathValid
  infer_instance

/-- The number of factors in the path alphabet is a unary polynomial-time function. -/
theorem coeffPathAlphabet_unary {H D : List Bool → ℕ} (hH : UnaryFn H) (hD : UnaryFn D) :
    UnaryFn fun z => coeffPathAlphabet (H z) (D z) :=
  (hH.add (UnaryFn.const 2)).mul (hD.mul hD)

private theorem coeffPathTerminal_unary {H D : List Bool → ℕ} (hH : UnaryFn H) (hD : UnaryFn D) :
    UnaryFn fun z => coeffPathTerminal (H z) (D z) :=
  (hH.add (UnaryFn.const 1)).mul (hD.mul hD)

/-- The terminal factor codes are computable in polynomial time. -/
theorem coeffPathSeedS_FP {H D L I : List Bool → ℕ}
    (hH : UnaryFn H) (hD : UnaryFn D) (hL : UnaryFn L) (hI : UnaryFn I) :
    (fun z => coeffPathSeedS (H z) (D z) (L z) (I z)) ∈ FP := by
  have hG := coeffPathAlphabet_unary hH hD
  have hT := coeffPathTerminal_unary hH hD
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hwidth := ((UnaryFn.const 2).mul hG).add h1
  exact flatMap_range_mem_FP' hL (ucode_FP hwidth.lift
    (UnaryFn.ite (FPPred.eq UnaryFn.idx h0) ((hT.lift.add hI.lift).add h1) h0))

/-- A numbered seed is exactly the corresponding one-factor word. -/
theorem coeffPathSeedS_eq {h copies depth index : ℕ}
    (hi : index < copies * copies) :
    ∃ j : Fin (coeffPathAlphabet h copies),
      j.val = coeffPathTerminal h copies + index ∧
      coeffPathSeedS h copies depth index =
        wordCode (coeffPathAlphabet h copies) depth [letOf j.val (by omega)] := by
  have hg : coeffPathTerminal h copies + index < coeffPathAlphabet h copies := by
    unfold coeffPathAlphabet coeffPathTerminal
    exact (Nat.add_lt_add_left hi _).trans_eq (by
      simpa only [one_mul] using (Nat.add_mul (h + 1) 1 (copies * copies)).symm)
  refine ⟨⟨_, hg⟩, rfl, ?_⟩
  unfold coeffPathSeedS wordCode
  refine List.flatMap_congr fun i _ => ?_
  rcases i with _ | i
  · simp [letIdx_letOf]
  · simp

/-- Represent the independent terminal inverse blocks, then close under one-factor extension. -/
def coeffPathSearchS (h copies depth rounds : ℕ) (test : List Bool → List Bool → Bool) :
    List Bool :=
  let g := coeffPathAlphabet h copies
  let seed := retainScanS g depth (copies * copies) (coeffPathSeedS h copies depth) test
  coeffPathBasisClosureS g depth rounds seed test

end Counting
