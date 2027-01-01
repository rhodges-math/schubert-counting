module

public import SchubertCounting.BruhatIntervals.Demazure.Greedy
public import SchubertCounting.BruhatIntervals.Demazure.GreedyOrder

/-!
# Greedy subexpressions on parabolic indices

Scanning a word from left to right, discard indices outside the parabolic subset and retain each
remaining right ascent. The resulting Boolean subexpression records positions in the original
word, including the positions discarded before taking the Demazure product.

## Main definitions

* `parabolicGreedySubexpression`: the greedy mask in the original word.

## Main results

* `parabolicGreedy_selectedWord`: its retained word agrees with the filtered scan.
* `parabolicGreedySubexpression_spec`: its retained word is reduced and has the filtered product.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Sections 2.2 and 2.4.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

open scoped Classical in
/-- Retain the right ascents indexed by a parabolic subset, at their original word positions. -/
noncomputable def parabolicGreedySubexpression (indices : Set S) :
    (word : List S) → W → Subexpression word
  | [], _ => ⟨[], rfl⟩
  | i :: word, w =>
    if i ∈ indices then
      (parabolicGreedySubexpression indices word (demazureStep cs w i)).cons i
        (decide (¬cs.IsRightDescent w i))
    else
      (parabolicGreedySubexpression indices word w).cons i false

open scoped Classical in
/-- Retaining the original positions gives the same letters as the filtered greedy scan. -/
theorem parabolicGreedy_selectedWord (indices : Set S) (word : List S) (w : W) :
    (parabolicGreedySubexpression cs indices word w).selectedWord =
      (greedySubexpression cs (word.filter fun i => decide (i ∈ indices)) w).selectedWord := by
  classical
  induction word generalizing w with
  | nil => rfl
  | cons i word ih =>
    by_cases hi : i ∈ indices
    · have hfilter : (i :: word).filter (fun j => decide (j ∈ indices)) =
          i :: word.filter (fun j => decide (j ∈ indices)) :=
        List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using hi)
      rw [hfilter]
      simp only [parabolicGreedySubexpression, hi, ↓reduceIte, greedySubexpression,
        Subexpression.selectedWord_cons, ih]
    · have hfilter : (i :: word).filter (fun j => decide (j ∈ indices)) =
          word.filter (fun j => decide (j ∈ indices)) :=
        List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using hi)
      rw [hfilter]
      simp only [parabolicGreedySubexpression, hi, ↓reduceIte,
        Subexpression.selectedWord_cons, Bool.false_eq_true, ih]

open scoped Classical in
/-- From the identity, the greedy subexpression is a reduced subword with the filtered product. -/
theorem parabolicGreedySubexpression_spec (indices : Set S) (word : List S) :
    (parabolicGreedySubexpression cs indices word 1).selectedWord.Sublist word ∧
      cs.IsReduced (parabolicGreedySubexpression cs indices word 1).selectedWord ∧
      cs.wordProd (parabolicGreedySubexpression cs indices word 1).selectedWord =
        demazureProduct cs (word.filter fun i => decide (i ∈ indices)) := by
  classical
  refine ⟨(parabolicGreedySubexpression cs indices word 1).selectedWord_sublist, ?_, ?_⟩
  · rw [parabolicGreedy_selectedWord cs indices word 1]
    exact (greedySubexpression_spec cs _).2.1
  · rw [parabolicGreedy_selectedWord cs indices word 1]
    exact (greedySubexpression_spec cs _).2.2

open scoped Classical in
/-- A greedy position is retained exactly when its index is allowed and its current step ascends. -/
theorem parabolicGreedySubexpression_choiceAt (indices : Set S) (word : List S) (w : W)
    (k : Fin word.length) :
    (parabolicGreedySubexpression cs indices word w).choiceAt k =
      decide (word[k.val] ∈ indices ∧
        ¬cs.IsRightDescent
          (w * (parabolicGreedySubexpression cs indices word w).prefixProd cs k.val) word[k.val])
            := by
  classical
  induction word generalizing w with
  | nil => exact Fin.elim0 k
  | cons i word ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · by_cases hi : i ∈ indices
      · simp [parabolicGreedySubexpression, hi, Subexpression.choiceAt_cons_zero,
          Subexpression.prefixProd_zero]
      · simp [parabolicGreedySubexpression, hi, Subexpression.choiceAt_cons_zero]
    · by_cases hi : i ∈ indices
      · by_cases hdesc : cs.IsRightDescent w i
        · simp only [parabolicGreedySubexpression, hi, ↓reduceIte,
            demazureStep_of_descent cs hdesc, hdesc, not_true_eq_false, decide_false,
            Subexpression.choiceAt_cons_succ, Subexpression.prefixProd_cons_succ,
            Bool.false_eq_true, one_mul, List.getElem_cons_succ, Fin.val_succ, ih]
        · simp only [parabolicGreedySubexpression, hi, ↓reduceIte,
            demazureStep_of_ascent cs hdesc, hdesc, not_false_eq_true, decide_true,
            Subexpression.choiceAt_cons_succ, Subexpression.prefixProd_cons_succ,
            List.getElem_cons_succ, Fin.val_succ, ih, mul_assoc]
      · simp only [parabolicGreedySubexpression, hi, ↓reduceIte,
          Subexpression.choiceAt_cons_succ, Subexpression.prefixProd_cons_succ,
          Bool.false_eq_true, one_mul, List.getElem_cons_succ, Fin.val_succ, ih]

end BruhatIntervals
