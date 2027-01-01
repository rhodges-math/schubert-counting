module

public import SchubertCounting.SchubertHardness.FactorStreamMetadata
public import SchubertCounting.CompactIncidence.SchubertData

/-!
# Canonical typed data of the validated permutation input

The total polynomial-time parser determines the three finite permutations, their prescribed
word lengths and labels, and the degree-compatibility condition.
-/

@[expose] public section

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming Schubert.FinPermutation CompactIncidence

/-- Each list of a validated triple satisfies the bounded permutation conditions. -/
theorem validPermutationTriple_list (z : List Bool) (h : ValidPermutationTriple z) (word : Fin 3) :
    BoundedPermutationList (inputDimension z) word.val z := by
  fin_cases word
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- One of the three finite input permutations recovered from its validated natural list. -/
def inputPermutation (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    Equiv.Perm (Fin (inputDimension z)) :=
  parsedPermutation (inputDimension z) word.val z (validPermutationTriple_list z h word)

/-- The permutation whose canonical word labels the selected occurrence block. -/
def inputWordPermutation (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    Equiv.Perm (Fin (inputDimension z)) :=
  parsedWordPermutation (decide (word.val < 2)) (inputDimension z) word.val z
    (validPermutationTriple_list z h word)

/-- Computed word lengths agree with the canonical finite permutation lengths. -/
theorem inputWordLength_eq (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    inputWordLength word z = length (inputWordPermutation word z h) :=
  boundedInversions_eq_wordLength _ _ _ z (validPermutationTriple_list z h word)

/-- Every computed valid word label is read from the prescribed canonical reduced word. -/
theorem inputWordLabel_eq (word : Fin 3) (q : ℕ) (z : List Bool) (h : ValidPermutationTriple z)
    (hq : q < inputWordLength word z) :
    inputWordLabel word q z =
      ((canonicalReducedWord (inputWordPermutation word z h)).map Fin.val).getD q 0 := by
  apply sortingQuery_eq_reducedWord _ _ _ _ z
    (validPermutationTriple_list z h word)
  change q < length (inputWordPermutation word z h)
  rwa [← inputWordLength_eq word z h]

/-- Degree compatibility computed on the original input permutations. -/
def inputIsBalanced (z : List Bool) : Prop :=
  boundedTripleInversionCount false (inputDimension z) 2 z =
    boundedTripleInversionCount false (inputDimension z) 0 z +
      boundedTripleInversionCount false (inputDimension z) 1 z

/-- The degree-compatibility check is polynomial-time. -/
theorem inputIsBalanced_fpPred : FPPred inputIsBalanced := by
  have hn := inputDimension_unary id_mem_FP
  exact FPPred.eq (boundedTripleInversionCount_unary false id_mem_FP hn (UnaryFn.const 2))
    ((boundedTripleInversionCount_unary false id_mem_FP hn (UnaryFn.const 0)).add
      (boundedTripleInversionCount_unary false id_mem_FP hn (UnaryFn.const 1)))

section FrameRow

attribute [local irreducible] inputDimension inputWordLength inputWordLabel

end FrameRow

end Sandwich
