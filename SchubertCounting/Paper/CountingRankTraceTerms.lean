module

public import SchubertCounting.Paper.CountingRankTraceWords

/-!
# Signed recurrence terms on permutation words

The three lists are the rising, falling and compensation terms of the
last-descent recurrence. Packing their endpoints preserves each term.
-/

@[expose] public section

namespace Counting.RankExample.Trace

open scoped BigOperators

/-- A pair of Schubert inputs with its signed coefficient in the recurrence. -/
structure SignedTerm (α : Type*) where
  /-- The sign of this term. -/
  sign : ℤ
  /-- The first factor. -/
  left : α
  /-- The second factor. -/
  right : α

/-- Map the two input factors without changing the sign. -/
def SignedTerm.map {α β : Type*} (f : α → β) (t : SignedTerm α) : SignedTerm β :=
  ⟨t.sign, f t.left, f t.right⟩

/-- The rising, falling and compensation terms of the last-descent recurrence for the pair `(p, q)`
at the descent `(r, s)`, for a given gap test and exchange of two positions. -/
def expand {α : Type*} (gap : α → Position → Position → Bool)
    (swap : α → Position → Position → α) (p q : α) (r s : Position) : List (SignedTerm α) :=
  let b := swap q r s
  let positions := List.finRange 14
  (positions.filterMap fun j => if gap p r j then some ⟨1, swap p r j, b⟩ else none) ++
    (positions.filterMap fun i => if gap p i r then some ⟨-1, swap p i r, b⟩ else none) ++
    (positions.filterMap fun i => if gap b i r then some ⟨1, p, swap b i r⟩ else none)

/-- The signed recurrence terms evaluated on packed words. -/
def wordTerms (p q : ℕ) (r s : Position) : List (SignedTerm ℕ) :=
  expand wordGap wordSwap p q r s

/-- The recurrence terms expressed as finite permutations. -/
def permTerms (p q : Permutation 14) (r s : Position) : List (SignedTerm (Permutation 14)) :=
  expand (fun v i j => decide (gapFree v i j)) exchange p q r s

/-- The digit computation lists the packed form of every recurrence term. -/
theorem wordTerms_perm (p q : Permutation 14) (r s : Position) :
    wordTerms (permWord p) (permWord q) r s =
      (permTerms p q r s).map (SignedTerm.map permWord) := by
  simp only [wordTerms, permTerms, expand, wordSwap_perm, wordGap_perm, List.map_append,
    List.map_filterMap, apply_ite, Option.map_some, Option.map_none,
    SignedTerm.map]

private theorem sum_filterMap_ite {α : Type*} (l : List α) (test : α → Prop) [DecidablePred test]
    (f : α → ℤ) :
    (l.filterMap fun i => if test i then some (f i) else none).sum =
      (l.map fun i => if test i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : test x <;> simp [h, ih]

private theorem sum_finRange {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

/-- The contribution of a signed pair to the coefficient at the indicated output. -/
noncomputable def permContribution (w : Permutation 14) (t : SignedTerm (Permutation 14)) : ℤ :=
  t.sign * coefficient t.left t.right w

/-- The sum of the contributions is the last-descent recurrence. -/
theorem coefficient_permTerms (p q w : Permutation 14) (r s : Position) (h : LastDescent q r s) :
    coefficient p q w = ((permTerms p q r s).map (permContribution w)).sum := by
  rw [h.recurrence p w]
  simp only [permTerms, expand, List.map_append, List.sum_append, List.map_filterMap,
    apply_ite, Option.map_some, Option.map_none, permContribution,
    one_mul, neg_one_mul, sum_filterMap_ite, sum_finRange, decide_eq_true_eq, riseTerms, fallTerms,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, neg_zero]

end Counting.RankExample.Trace
