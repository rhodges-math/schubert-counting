module

public import SchubertCounting.BruhatIntervals.Demazure.Basic
public import SchubertCounting.BruhatIntervals.Words.Positions

/-!
# Greedy reduced subexpressions

The increasing-length steps in a word form a reduced subword representing its Demazure product.
The construction records the retained positions as a Boolean subexpression.

## Main definitions

* `greedySubexpression`: retain each right ascent while scanning a word from left to right.

## Main results

* `greedySubexpression_spec`: the retained word is reduced and represents the Demazure product.

## Implementation notes

The recursive construction carries the current group element. Position zero is the first letter.

## References

* S. V. Tsaranov, *Representation and classification of Coxeter monoids*, European Journal of
  Combinatorics 11 (1990), 189–204, Theorem 1.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

open scoped Classical in
/-- The subexpression that retains precisely the right ascents from a given starting element. -/
noncomputable def greedySubexpression : (word : List S) → W → Subexpression word
  | [], _ => ⟨[], rfl⟩
  | i :: word, w =>
    (greedySubexpression word (demazureStep cs w i)).cons i
      (decide (¬cs.IsRightDescent w i))

/-- The empty word has an empty greedy retained word. -/
@[simp] theorem greedySubexpression_nil (w : W) :
    (greedySubexpression cs [] w).selectedWord = [] := rfl

/-- A right descent omits the first letter of a greedy subexpression. -/
theorem greedySubexpression_of_descent (word : List S) {w : W} {i : S}
    (h : cs.IsRightDescent w i) :
    (greedySubexpression cs (i :: word) w).selectedWord =
      (greedySubexpression cs word w).selectedWord := by
  classical
  simp only [greedySubexpression, demazureStep_of_descent cs h, h, not_true_eq_false,
    decide_false, Subexpression.selectedWord_cons, Bool.false_eq_true, ↓reduceIte]

/-- A right ascent retains the first letter of a greedy subexpression. -/
theorem greedySubexpression_of_ascent (word : List S) {w : W} {i : S}
    (h : ¬cs.IsRightDescent w i) :
    (greedySubexpression cs (i :: word) w).selectedWord =
      i :: (greedySubexpression cs word (w * cs.simple i)).selectedWord := by
  classical
  simp only [greedySubexpression, demazureStep_of_ascent cs h, h, not_false_eq_true,
    decide_true, Subexpression.selectedWord_cons, ↓reduceIte]

/-- The retained greedy letters spell the result of all Demazure steps from the same start. -/
theorem greedySubexpression_product (word : List S) (w : W) :
    w * cs.wordProd (greedySubexpression cs word w).selectedWord =
      word.foldl (demazureStep cs) w := by
  classical
  induction word generalizing w with
  | nil => simp only [greedySubexpression_nil, cs.wordProd_nil, mul_one, List.foldl_nil]
  | cons i word ih =>
    by_cases h : cs.IsRightDescent w i
    · rw [greedySubexpression_of_descent cs word h, List.foldl_cons,
        demazureStep_of_descent cs h]
      exact ih w
    · rw [greedySubexpression_of_ascent cs word h, cs.wordProd_cons, ← mul_assoc,
        List.foldl_cons, demazureStep_of_ascent cs h]
      exact ih (w * cs.simple i)

/-- The number of retained greedy letters equals the increase in Coxeter length. -/
theorem length_greedySubexpression (word : List S) (w : W) :
    cs.length (word.foldl (demazureStep cs) w) =
      cs.length w + (greedySubexpression cs word w).selectedWord.length := by
  classical
  induction word generalizing w with
  | nil => simp only [List.foldl_nil, greedySubexpression_nil, List.length_nil, Nat.add_zero]
  | cons i word ih =>
    by_cases h : cs.IsRightDescent w i
    · rw [greedySubexpression_of_descent cs word h, List.foldl_cons,
        demazureStep_of_descent cs h]
      exact ih w
    · rw [greedySubexpression_of_ascent cs word h, List.foldl_cons,
        demazureStep_of_ascent cs h, ih, cs.not_isRightDescent_iff.mp h, List.length_cons]
      omega

/-- From the identity, the retained greedy word is reduced and represents the Demazure product. -/
theorem greedySubexpression_spec (word : List S) :
    (greedySubexpression cs word 1).selectedWord.Sublist word ∧
      cs.IsReduced (greedySubexpression cs word 1).selectedWord ∧
      cs.wordProd (greedySubexpression cs word 1).selectedWord =
        demazureProduct cs word := by
  have hproduct := greedySubexpression_product cs word 1
  simp only [one_mul] at hproduct
  refine ⟨(greedySubexpression cs word 1).selectedWord_sublist, ?_, hproduct⟩
  rw [CoxeterSystem.IsReduced, hproduct]
  simpa only [cs.length_one, Nat.zero_add] using length_greedySubexpression cs word 1

end BruhatIntervals
