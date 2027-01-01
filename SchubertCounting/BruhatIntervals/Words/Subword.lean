module

public import SchubertCounting.BruhatIntervals.Words.Subexpression

/-!
# Subexpressions and subwords

The retained letters of a Boolean subexpression form a subword, and every subword is obtained
this way. Their products agree.

## Main definitions

* `Subexpression.selectedWord`: the retained letters of a subexpression.
* `Subexpression.cons`: prepend a letter and its Boolean choice.
* `Subexpression.choiceAt`: the Boolean choice at a position of the word.
* `Subexpression.ofChoices`: construct a subexpression from choices indexed by positions.
* `Subexpression.append`: concatenate subexpressions together with their words.

## Main results

* `Subexpression.selectedWord_sublist`: retained letters form a subword.
* `exists_selectedWord_eq`: every subword arises from a subexpression.
* `Subexpression.wordProd_selectedWord`: subexpression and subword products agree.
* `subexpression_subword_property`: Bruhat comparison is the existence of a subexpression.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), Section 2.2.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- The subword of the letters of a word at the positions marked `true` by a choice list. -/
def selectedLetters : List S → List Bool → List S
  | i :: word, choice :: choices =>
    if choice then i :: selectedLetters word choices else selectedLetters word choices
  | _, _ => []

private theorem selectedLetters_sublist (word : List S) (choices : List Bool) :
    (selectedLetters word choices).Sublist word := by
  induction word generalizing choices with
  | nil => simp only [selectedLetters, List.Sublist.refl]
  | cons i word ih =>
    cases choices with
    | nil => simp only [selectedLetters, List.nil_sublist]
    | cons choice choices =>
      cases choice
      · exact List.Sublist.cons i (ih choices)
      · exact List.Sublist.cons_cons i (ih choices)

private theorem selectedLetters_prod (word : List S) (choices : List Bool) :
    cs.wordProd (selectedLetters word choices) =
      ((word.zip choices).map (fun factor => if factor.2 then cs.simple factor.1 else 1)).prod := by
  induction word generalizing choices with
  | nil => simp only [selectedLetters, List.zip_nil_left, List.map_nil, List.prod_nil,
      cs.wordProd_nil]
  | cons i word ih =>
    cases choices with
    | nil => simp only [selectedLetters, List.zip_nil_right, List.map_nil, List.prod_nil,
        cs.wordProd_nil]
    | cons choice choices =>
      cases choice <;>
        simp only [selectedLetters, Bool.false_eq_true, ↓reduceIte,
          List.zip_cons_cons, List.map_cons, List.prod_cons, one_mul, cs.wordProd_cons, ih]

private theorem selectedLetters_append (first second : List S)
    (firstChoices secondChoices : List Bool) (hlen : firstChoices.length = first.length) :
    selectedLetters (first ++ second) (firstChoices ++ secondChoices) =
      selectedLetters first firstChoices ++ selectedLetters second secondChoices := by
  induction first generalizing firstChoices with
  | nil =>
    have hnil : firstChoices = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil]
    rfl
  | cons i first ih =>
    cases firstChoices with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons keep choices =>
      have htail : choices.length = first.length := Nat.succ.inj hlen
      cases keep <;>
        simp only [List.cons_append, selectedLetters, Bool.false_eq_true, ↓reduceIte,
          ih choices htail]

private theorem selectedLetters_reverse (word : List S) (choices : List Bool)
    (hlen : choices.length = word.length) :
    selectedLetters word.reverse choices.reverse = (selectedLetters word choices).reverse := by
  induction word generalizing choices with
  | nil =>
    have hnil : choices = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil]
    rfl
  | cons i word ih =>
    cases choices with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons keep choices =>
      have htail : choices.length = word.length := Nat.succ.inj hlen
      rw [List.reverse_cons, List.reverse_cons,
        selectedLetters_append word.reverse [i] choices.reverse [keep]
          (by simpa only [List.length_reverse] using htail)]
      cases keep <;> simp only [selectedLetters, Bool.false_eq_true, ↓reduceIte,
        List.reverse_cons, List.append_nil, ih choices htail]

private theorem exists_selectedLetters {subword word : List S} (h : subword.Sublist word) :
    ∃ choices : List Bool, choices.length = word.length ∧
      selectedLetters word choices = subword := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons i _ ih =>
    obtain ⟨choices, hlength, hselected⟩ := ih
    exact ⟨false :: choices, by simpa only [List.length_cons] using congrArg (· + 1) hlength,
      by simpa only [selectedLetters, Bool.false_eq_true, ↓reduceIte] using hselected⟩
  | cons_cons i _ ih =>
    obtain ⟨choices, hlength, hselected⟩ := ih
    exact ⟨true :: choices, by simpa only [List.length_cons] using congrArg (· + 1) hlength,
      by simpa only [selectedLetters, ↓reduceIte] using congrArg (i :: ·) hselected⟩

namespace Subexpression

variable {word : List S} (expression : Subexpression word)

/-- The word obtained by retaining exactly the chosen letters of a subexpression. -/
def selectedWord : List S := selectedLetters word expression.choices

/-- Reverse a word and its subexpression together. -/
def reverse : Subexpression word.reverse where
  choices := expression.choices.reverse
  length_choices := by simp only [List.length_reverse, expression.length_choices]

/-- Reversing the choices reverses the retained word. -/
@[simp] theorem selectedWord_reverse : expression.reverse.selectedWord =
    expression.selectedWord.reverse :=
  selectedLetters_reverse word expression.choices expression.length_choices

/-- The choice at a position of the original word. -/
def choiceAt (k : Fin word.length) : Bool :=
  expression.choices[k.val]'(by rw [expression.length_choices]; exact k.isLt)

/-- Construct a subexpression from one Boolean choice for each word position. -/
def ofChoices (word : List S) (choices : Fin word.length → Bool) : Subexpression word where
  choices := List.ofFn choices
  length_choices := List.length_ofFn

/-- Constructing from indexed choices preserves every position's choice. -/
@[simp] theorem choiceAt_ofChoices (word : List S) (choices : Fin word.length → Bool)
    (k : Fin word.length) : (ofChoices word choices).choiceAt k = choices k := by
  simp only [choiceAt, ofChoices, List.getElem_ofFn]

/-- A subexpression is determined by its choices at the positions of its word. -/
theorem choiceAt_injective :
    Function.Injective (fun expression : Subexpression word => expression.choiceAt) := by
  intro first second h
  obtain ⟨firstChoices, hfirst⟩ := first
  obtain ⟨secondChoices, hsecond⟩ := second
  have hchoices : firstChoices = secondChoices := by
    apply List.ext_getElem
    · exact hfirst.trans hsecond.symm
    · intro n hn hn'
      exact congrFun h ⟨n, by omega⟩
  cases hchoices
  rfl

/-- Equal words and choice lists determine heterogeneously equal subexpressions. -/
theorem heq_of_choices_eq {otherWord : List S} (other : Subexpression otherWord)
    (hword : word = otherWord) (hchoices : expression.choices = other.choices) :
    HEq expression other := by
  cases hword
  obtain ⟨firstChoices, hfirst⟩ := expression
  obtain ⟨secondChoices, hsecond⟩ := other
  cases hchoices
  rfl

/-- Heterogeneous equality over equal words preserves their retained words. -/
theorem selectedWord_eq_of_heq {otherWord : List S} (other : Subexpression otherWord)
    (hword : word = otherWord) (h : HEq expression other) :
    expression.selectedWord = other.selectedWord := by
  cases hword
  cases h
  rfl

/-- Restrict a subexpression to the letters after its first `n` positions. -/
def drop (n : ℕ) : Subexpression (word.drop n) where
  choices := expression.choices.drop n
  length_choices := by simp only [List.length_drop, expression.length_choices]

/-- Equal Boolean choices before a position give equal subexpression prefix products. -/
theorem prefixProd_eq_of_choiceAt_eq_before (second : Subexpression word) (k : ℕ)
    (h : ∀ q : Fin word.length, q.val < k → expression.choiceAt q = second.choiceAt q) :
    expression.prefixProd cs k = second.prefixProd cs k := by
  apply congrArg List.prod
  apply List.ext_getElem
  · simp only [List.length_take, expression.length_factors cs, second.length_factors cs]
  · intro n hn hn'
    have hnword : n < word.length := by
      rw [List.length_take, expression.length_factors cs] at hn
      omega
    have hnk : n < k := by
      rw [List.length_take] at hn
      omega
    have hchoice : expression.choices[n]'(by rw [expression.length_choices]; exact hnword) =
        second.choices[n]'(by rw [second.length_choices]; exact hnword) := h ⟨n, hnword⟩ hnk
    simp only [List.getElem_take, factors, List.getElem_map, List.getElem_zip, hchoice]

/-- Prepending a Boolean choice adds the corresponding first letter to a subexpression. -/
def cons (i : S) (keep : Bool) : Subexpression (i :: word) where
  choices := keep :: expression.choices
  length_choices := congrArg Nat.succ expression.length_choices

/-- Prepending the same choice preserves heterogeneous equality over equal words. -/
theorem heq_cons {otherWord : List S} (other : Subexpression otherWord)
    (hword : word = otherWord) (h : HEq expression other) (i : S) (keep : Bool) :
    HEq (expression.cons i keep) (other.cons i keep) := by
  cases hword
  cases h
  rfl

/-- The first choice of a prepended subexpression is the prepended Boolean. -/
theorem choiceAt_cons_zero (i : S) (keep : Bool) :
    (expression.cons i keep).choiceAt 0 = keep := rfl

/-- Later choices of a prepended subexpression are its original choices. -/
theorem choiceAt_cons_succ (i : S) (keep : Bool) (k : Fin word.length) :
    (expression.cons i keep).choiceAt k.succ = expression.choiceAt k := rfl

/-- A nonempty prefix product of a prepended subexpression starts with its chosen first factor. -/
theorem prefixProd_cons_succ (i : S) (keep : Bool) (n : ℕ) :
    (expression.cons i keep).prefixProd cs (n + 1) =
      (if keep then cs.simple i else 1) * expression.prefixProd cs n := by
  simp only [prefixProd, factors, cons, List.zip_cons_cons, List.map_cons,
    List.take_succ_cons, List.prod_cons]

/-- A prepended letter occurs in the selected word exactly when its choice is true. -/
theorem selectedWord_cons (i : S) (keep : Bool) :
    (expression.cons i keep).selectedWord =
      if keep then i :: expression.selectedWord else expression.selectedWord := rfl

/-- Concatenate the choices of two subexpressions. -/
def append {otherWord : List S} (other : Subexpression otherWord) :
    Subexpression (word ++ otherWord) where
  choices := expression.choices ++ other.choices
  length_choices := by
    simp only [List.length_append, expression.length_choices, other.length_choices]

/-- In the first part of a concatenation, the choices are those of the first subexpression. -/
theorem choiceAt_append_left {otherWord : List S} (other : Subexpression otherWord)
    (k : Fin word.length) :
    (expression.append other).choiceAt
      ⟨k.val, by simp only [List.length_append]; omega⟩ = expression.choiceAt k := by
  simp only [choiceAt, append,
    List.getElem_append_left (by rw [expression.length_choices]; exact k.isLt)]

/-- In the second part of a concatenation, the choices are those of the second subexpression. -/
theorem choiceAt_append_right {otherWord : List S} (other : Subexpression otherWord)
    (k : Fin otherWord.length) :
    (expression.append other).choiceAt
      ⟨word.length + k.val, by simp only [List.length_append]; omega⟩ = other.choiceAt k := by
  have hindex : expression.choices.length ≤ word.length + k.val := by
    rw [expression.length_choices]
    omega
  simp only [choiceAt, append,
    List.getElem_append_right hindex,
    expression.length_choices, Nat.add_sub_cancel_left]

/-- Retaining letters commutes with concatenating subexpressions. -/
theorem selectedWord_append {otherWord : List S} (other : Subexpression otherWord) :
    (expression.append other).selectedWord = expression.selectedWord ++ other.selectedWord :=
  selectedLetters_append word otherWord expression.choices other.choices expression.length_choices

/-- The retained letters of a subexpression form a subword of its word. -/
theorem selectedWord_sublist : expression.selectedWord.Sublist word :=
  selectedLetters_sublist word expression.choices

/-- The product of the retained letters equals the product of the subexpression. -/
theorem wordProd_selectedWord :
    cs.wordProd expression.selectedWord = expression.prefixProd cs word.length := by
  rw [expression.prefixProd_length cs]
  exact selectedLetters_prod cs word expression.choices

/-- A constant subexpression step is exactly an omitted Boolean choice. -/
theorem equalSteps_iff_choiceAt (j : Fin word.length) :
    j ∈ equalSteps cs expression ↔ expression.choiceAt j = false := by
  constructor
  · intro hequal
    by_cases hfalse : expression.choiceAt j = false
    · exact hfalse
    have htrue : expression.choiceAt j = true := Bool.eq_true_of_ne_false hfalse
    have hsucc := expression.prefixProd_succ cs j
    change expression.prefixProd cs (j.val + 1) = expression.prefixProd cs j.val *
      (if expression.choiceAt j then cs.simple word[j.val] else 1) at hsucc
    simp only [htrue, ↓reduceIte] at hsucc
    change expression.prefixProd cs j.val = expression.prefixProd cs (j.val + 1) at hequal
    have heq := hequal.trans hsucc
    have hone : 1 = cs.simple word[j.val] := mul_left_cancel (by
      simpa only [mul_one] using heq)
    have hlength := congrArg cs.length hone
    simp only [cs.length_one, cs.length_simple] at hlength
    contradiction
  · intro hfalse
    change expression.prefixProd cs j.val = expression.prefixProd cs (j.val + 1)
    rw [expression.prefixProd_succ cs j]
    change expression.prefixProd cs j.val = expression.prefixProd cs j.val *
      (if expression.choiceAt j then cs.simple word[j.val] else 1)
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, mul_one]

end Subexpression

/-- Every subword is the retained word of a Boolean subexpression. -/
theorem exists_selectedWord_eq {subword word : List S} (h : subword.Sublist word) :
    ∃ expression : Subexpression word, expression.selectedWord = subword := by
  obtain ⟨choices, hlength, hselected⟩ := exists_selectedLetters h
  exact ⟨⟨choices, hlength⟩, hselected⟩

/-- For a fixed reduced word of `w`, an element is below `w` exactly when a subexpression
evaluates to it. -/
theorem subexpression_subword_property {u w : W} {word : List S} (hred : cs.IsReduced word)
    (hword : cs.wordProd word = w) :
    cs.BruhatLE u w ↔ ∃ expression : Subexpression word,
      expression.prefixProd cs word.length = u := by
  constructor
  · intro h
    obtain ⟨subword, hsub, hprod⟩ := (subword_property cs hred hword).mp h
    obtain ⟨expression, hselected⟩ := exists_selectedWord_eq hsub
    refine ⟨expression, ?_⟩
    rw [← expression.wordProd_selectedWord cs, hselected, hprod]
  · rintro ⟨expression, hprod⟩
    exact (subword_property cs hred hword).mpr
      ⟨expression.selectedWord, expression.selectedWord_sublist,
        (expression.wordProd_selectedWord cs).trans hprod⟩

end BruhatIntervals
