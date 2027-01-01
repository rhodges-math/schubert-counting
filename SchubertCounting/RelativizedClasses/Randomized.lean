module

public import SchubertCounting.RelativizedClasses.WitnessCounts

/-!
# Randomized exact counts and advice

Randomized counting requires exact equality on at least two thirds of equally likely binary
seeds. Advice is a polynomial-length string fixed by the original input length alone.
-/

@[expose] public section

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Exact randomized counting with a polynomial-length seed and success at least two thirds. -/
def BPSharpP : Set (List Bool → ℕ) :=
  {f | ∃ g ∈ SharpP, ∃ q : Polynomial ℕ, ∀ x,
    2 * 2 ^ q.eval x.length ≤
      3 * ((Finset.univ : Finset (Fin (q.eval x.length) → Bool)).filter
        fun seed => g (pair x (List.ofFn seed)) = f x).card}

end RelativizedClasses
