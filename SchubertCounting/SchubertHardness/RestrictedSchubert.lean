module

public import SchubertCounting.SchubertHardness.SchubertInput
public import SchubertCounting.FlagVarieties.TypeA.Permutations.CanonicalWords

/-! # The restriction to nonadjacent simple reflections

The second factor is a product of simple reflections with increasing cuts and a gap
of at least two. The standard input encoding and the value of the coefficient stay fixed.
-/

@[expose] public section

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation
open scoped Classical

/-- A finite permutation is a product of simple reflections at pairwise nonadjacent cuts. -/
def IsNonadjacentSimpleProduct {n : ℕ} (v : Equiv.Perm (Fin n)) : Prop :=
  ∃ cuts : List (Fin (n - 1)), cuts.Pairwise (fun i j => i.val + 1 < j.val) ∧
    v = (cuts.map (fun i => adjacentTransposition (adjacentPositionOfIndex i))).prod

/-- A valid input is allowed exactly when its second permutation has the required product. -/
def NonadjacentSchubertCode (code : List Bool) : Prop :=
  ∃ valid : PaperTripleValid code,
    IsNonadjacentSimpleProduct (inputPermutation 1 (paperTripleToInternal code)
      (validPermutationTriple_translation valid))

/-- The restricted counting function returns zero on all other strings. -/
def schubertNonadj (code : List Bool) : ℕ :=
  if NonadjacentSchubertCode code then schubert code else 0

end Sandwich
