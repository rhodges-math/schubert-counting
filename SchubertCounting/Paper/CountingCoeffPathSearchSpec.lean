module

public import SchubertCounting.Paper.CountingCoeffPathBasisClosure
public import SchubertCounting.Paper.CountingCoeffPathSeeds

/-!
# Correctness of the seeded path search

The terminal inverse blocks provide the seeds. Closing their span under the
factor operations returns a basis of the iterated reachable subspace.
-/

@[expose] public section

namespace Counting

open SkewFields SkewFP CanonFP OptFP LinearProgramming

/-- A terminal word with the indicated pair of copy coordinates. -/
def coeffPathSeedWord (h copies : ℕ) (i : Fin (copies * copies)) :
    Word (Fin (coeffPathAlphabet h copies)) :=
  [letOf (coeffPathTerminal h copies + i.val) (by
    have hi := i.isLt
    unfold coeffPathTerminal coeffPathAlphabet
    have he : (h + 2) * (copies * copies) =
        (h + 1) * (copies * copies) + copies * copies := by
      simpa only [one_mul] using Nat.add_mul (h + 1) 1 (copies * copies)
    omega)]

/-- Enumerate exactly the terminal inverse copy blocks. -/
def coeffPathSeedWords (h copies : ℕ) : List (Word (Fin (coeffPathAlphabet h copies))) :=
  List.ofFn (coeffPathSeedWord h copies)

private theorem coeffPathSeedS_word {h copies depth : ℕ} (i : Fin (copies * copies)) :
    coeffPathSeedS h copies depth i.val =
      wordCode (coeffPathAlphabet h copies) depth (coeffPathSeedWord h copies i) := by
  obtain ⟨j, hj, he⟩ := coeffPathSeedS_eq (depth := depth) (h := h) i.isLt
  rw [he, coeffPathSeedWord]
  simp only [hj]

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

end Counting
