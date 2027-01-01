module

public import SchubertCounting.BruhatIntervals.Words.Prefix
public import Mathlib.Data.List.Count

/-!
# Counting retained and omitted positions

The length of a retained word is the number of true Boolean choices. The complementary count
records omitted positions. In particular, a retained word shorter by one has precisely one omitted
position in its original word.

## Main results

* `Subexpression.selectedWord_length_eq_count`: retained length counts true choices.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), Section 2.2.
-/

@[expose] public section

namespace BruhatIntervals

private theorem bool_count_add (choices : List Bool) :
    choices.count true + choices.count false = choices.length := by
  induction choices with
  | nil => rfl
  | cons keep choices ih =>
    cases keep <;> simp_all <;> omega

private theorem all_true_of_count_false_zero {choices : List Bool}
    (h : choices.count false = 0) : ∀ k : Fin choices.length, choices[k.val] = true := by
  induction choices with
  | nil => exact fun k => Fin.elim0 k
  | cons keep choices ih =>
    cases keep with
    | false => simp at h
    | true =>
      have htail : choices.count false = 0 := by simpa using h
      intro k
      exact Fin.cases rfl (fun q => ih htail q) k

private theorem existsUnique_false_of_count_one {choices : List Bool}
    (h : choices.count false = 1) : ∃! k : Fin choices.length, choices[k.val] = false := by
  induction choices with
  | nil => simp at h
  | cons keep choices ih =>
    cases keep with
    | false =>
      have htail : choices.count false = 0 := by simpa using h
      refine ⟨0, rfl, ?_⟩
      intro k
      refine Fin.cases (fun _ => rfl) (fun q hq => ?_) k
      have htrue := all_true_of_count_false_zero htail q
      have : true = false := htrue.symm.trans hq
      cases this
    | true =>
      have htail : choices.count false = 1 := by simpa using h
      obtain ⟨q, hq, huniq⟩ := ih htail
      refine ⟨q.succ, hq, ?_⟩
      intro k
      refine Fin.cases (fun hk => ?_) (fun p hp => ?_) k
      · cases hk
      · exact congrArg Fin.succ (huniq p hp)

/-- Turn the `r`-th retained position (counting from zero) of a choice list into an omitted one; the
list is unchanged if fewer positions are retained. -/
def omitRetainedChoice : List Bool → ℕ → List Bool
  | [], _ => []
  | false :: choices, r => false :: omitRetainedChoice choices r
  | true :: choices, 0 => false :: choices
  | true :: choices, r + 1 => true :: omitRetainedChoice choices r

/-- Omitting a retained position does not change the length of a choice list. -/
theorem length_omitRetainedChoice (choices : List Bool) (r : ℕ) :
    (omitRetainedChoice choices r).length = choices.length := by
  induction choices generalizing r with
  | nil => rfl
  | cons keep choices ih =>
    cases keep <;> cases r <;> simp only [omitRetainedChoice, List.length_cons, ih]

namespace Subexpression

variable {S : Type*} {word : List S} (expression : Subexpression word)

/-- The retained length is the count of true choices. -/
theorem selectedWord_length_eq_count :
    expression.selectedWord.length = expression.choices.count true := by
  induction word with
  | nil =>
    obtain ⟨choices, hlength⟩ := expression
    have hnil : choices = [] := List.eq_nil_of_length_eq_zero hlength
    subst choices
    rfl
  | cons i word ih =>
    obtain ⟨choices, hlength⟩ := expression
    cases choices with
    | nil => simp at hlength
    | cons keep choices =>
      let tail : Subexpression word := ⟨choices, Nat.succ.inj hlength⟩
      cases keep with
      | false =>
        change (tail.cons i false).selectedWord.length = (false :: choices).count true
        simpa [selectedWord_cons, tail] using ih tail
      | true =>
        change (tail.cons i true).selectedWord.length = (true :: choices).count true
        simpa [selectedWord_cons, tail] using congrArg Nat.succ (ih tail)

/-- Retained and omitted counts add to the length of the original word. -/
theorem selectedWord_length_add_count_false :
    expression.selectedWord.length + expression.choices.count false = word.length := by
  rw [expression.selectedWord_length_eq_count, bool_count_add, expression.length_choices]

/-- A retained word of full length retains every original position. -/
theorem choiceAt_eq_true_of_length_eq (hlength : expression.selectedWord.length = word.length)
    (k : Fin word.length) : expression.choiceAt k = true := by
  have hcount : expression.choices.count false = 0 := by
    have hsum := expression.selectedWord_length_add_count_false
    omega
  exact all_true_of_count_false_zero hcount (Fin.cast expression.length_choices.symm k)

/-- The constant true mask retains the complete word. -/
theorem selectedWord_ofChoices_true (word : List S) :
    (ofChoices word fun _ => true).selectedWord = word := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    have hcons : ofChoices (i :: word) (fun _ => true) =
        (ofChoices word fun _ => true).cons i true := by
      apply choiceAt_injective
      funext k
      change (ofChoices (i :: word) fun _ => true).choiceAt k =
        ((ofChoices word fun _ => true).cons i true).choiceAt k
      rw [choiceAt_ofChoices]
      refine Fin.cases ?_ (fun q => ?_) k
      · rw [choiceAt_cons_zero]
      · rw [choiceAt_cons_succ, choiceAt_ofChoices]
    rw [hcons, selectedWord_cons]
    simpa only [↓reduceIte] using congrArg (i :: ·) ih

/-- The constant false mask retains the empty word. -/
theorem selectedWord_ofChoices_false (word : List S) :
    (ofChoices word fun _ => false).selectedWord = [] := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    have hcons : ofChoices (i :: word) (fun _ => false) =
        (ofChoices word fun _ => false).cons i false := by
      apply choiceAt_injective
      funext k
      change (ofChoices (i :: word) fun _ => false).choiceAt k =
        ((ofChoices word fun _ => false).cons i false).choiceAt k
      refine Fin.cases ?_ (fun q => ?_) k
      · rw [choiceAt_ofChoices, choiceAt_cons_zero]
      · rw [choiceAt_ofChoices, choiceAt_cons_succ, choiceAt_ofChoices]
    rw [hcons, selectedWord_cons]
    simpa only [Bool.false_eq_true, ↓reduceIte] using ih

/-- Retaining every Boolean position retains the complete word. -/
theorem selectedWord_eq_of_choiceAt_true (h : ∀ k : Fin word.length, expression.choiceAt k = true) :
    expression.selectedWord = word := by
  have heq : expression = ofChoices word (fun _ => true) := by
    apply choiceAt_injective
    funext k
    change expression.choiceAt k = (ofChoices word fun _ => true).choiceAt k
    rw [choiceAt_ofChoices]
    exact h k
  rw [heq, selectedWord_ofChoices_true]

/-- Omit the retained letter with the specified rank among retained positions. -/
def eraseRetained (r : ℕ) : Subexpression word where
  choices := omitRetainedChoice expression.choices r
  length_choices := (length_omitRetainedChoice _ _).trans expression.length_choices

end Subexpression

end BruhatIntervals
