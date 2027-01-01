module

public import SchubertCounting.BruhatIntervals.Words.Subword

/-! # Prefixes of subexpressions

Taking initial letters commutes with the choices, factors and prefix products of a
subexpression. Distinguished and positive subexpressions retain those properties on prefixes.

## Main definitions

* `Subexpression.take`: the subexpression on the first letters of its word.

## Main results

* `Subexpression.factors_take`: taking letters takes the same prefix of the factors.
* `Subexpression.prefixProd_take`: prefix products agree up to the truncation point.
* `IsDistinguished.take`: every prefix of a distinguished subexpression is distinguished.
* `IsPositive.take`: every prefix of a positive subexpression is positive.
-/

@[expose] public section

namespace BruhatIntervals

variable {Index W : Type*} [Group W] {matrix : CoxeterMatrix Index}
  (cs : CoxeterSystem matrix W) {word : List Index}

namespace Subexpression

variable (expression : Subexpression word)

/-- The choices on the first `n` letters form a subexpression of the corresponding prefix. -/
def take (n : ℕ) : Subexpression (word.take n) where
  choices := expression.choices.take n
  length_choices := by simp only [List.length_take, expression.length_choices]

/-- A position of a prefix is the same numbered position in the original word. -/
def takePosition (n : ℕ) (j : Fin (word.take n).length) : Fin word.length :=
  ⟨j.val, lt_of_lt_of_le j.isLt (by
    simp only [List.length_take]
    exact Nat.min_le_right _ _)⟩

/-- Taking the first letters takes the same prefix of the subexpression factors. -/
theorem factors_take (n : ℕ) :
    (expression.take n).factors cs = (expression.factors cs).take n := by
  apply List.ext_getElem
  · simp only [length_factors, List.length_take]
  · intro i hi hi'
    simp only [factors, List.getElem_map, List.getElem_zip, List.getElem_take, take]

/-- Prefix products of a truncated subexpression agree up to its truncation point. -/
theorem prefixProd_take (n k : ℕ) :
    (expression.take n).prefixProd cs k = expression.prefixProd cs (min k n) := by
  simp only [prefixProd, factors_take, List.take_take, Nat.min_comm]

/-- The retained prefix and suffix concatenate to the full retained word. -/
theorem selectedWord_take_append_drop (n : ℕ) :
    (expression.take n).selectedWord ++ (expression.drop n).selectedWord =
      expression.selectedWord := by
  have hword : word.take n ++ word.drop n = word := List.take_append_drop _ _
  have hmask : HEq ((expression.take n).append (expression.drop n)) expression := by
    apply heq_of_choices_eq _ _ hword
    change expression.choices.take n ++ expression.choices.drop n = expression.choices
    exact List.take_append_drop _ _
  have hselected := ((expression.take n).append (expression.drop n)).selectedWord_eq_of_heq
    expression hword hmask
  simpa only [selectedWord_append] using hselected

/-- The product of the retained prefix is the corresponding subexpression prefix product. -/
theorem wordProd_selectedWord_take (n : ℕ) :
    cs.wordProd (expression.take n).selectedWord = expression.prefixProd cs n := by
  calc
    cs.wordProd (expression.take n).selectedWord = ((expression.take n).factors cs).prod :=
      ((expression.take n).wordProd_selectedWord cs).trans ((expression.take n).prefixProd_length
        cs)
    _ = expression.prefixProd cs n := by rw [factors_take]; rfl

/-- Reduced retained words have reduced retained prefixes. -/
theorem isReduced_selectedWord_take (hred : cs.IsReduced expression.selectedWord) (n : ℕ) :
    cs.IsReduced (expression.take n).selectedWord := by
  have hsplit := expression.selectedWord_take_append_drop n
  have h := hred.take (expression.take n).selectedWord.length
  rw [← hsplit] at h
  simpa using h

/-- Passing one position adds its letter to the retained prefix exactly when its choice is true. -/
theorem selectedWord_take_succ (k : Fin word.length) :
    (expression.take (k.val + 1)).selectedWord =
      if expression.choiceAt k then (expression.take k.val).selectedWord ++ [word[k.val]]
      else (expression.take k.val).selectedWord := by
  have hk : k.val < expression.choices.length := by
    rw [expression.length_choices]
    exact k.isLt
  let single : Subexpression [word[k.val]] :=
    (⟨[], rfl⟩ : Subexpression ([] : List Index)).cons word[k.val] (expression.choiceAt k)
  have hword : word.take (k.val + 1) = word.take k.val ++ [word[k.val]] :=
    List.take_succ_eq_append_getElem k.isLt
  have hmask : HEq (expression.take (k.val + 1)) ((expression.take k.val).append single) := by
    apply heq_of_choices_eq _ _ hword
    change expression.choices.take (k.val + 1) =
      expression.choices.take k.val ++ [expression.choices[k.val]]
    exact List.take_succ_eq_append_getElem hk
  have hselected := (expression.take (k.val + 1)).selectedWord_eq_of_heq _ hword hmask
  rw [hselected, selectedWord_append, selectedWord_cons]
  change (expression.take k.val).selectedWord ++
    (if expression.choiceAt k then [word[k.val]] else []) = _
  cases expression.choiceAt k <;> simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- Every retained letter occurs in the retained word. -/
theorem getElem_mem_selectedWord (k : Fin word.length) (hkeep : expression.choiceAt k = true) :
    word[k.val] ∈ expression.selectedWord := by
  rw [← expression.selectedWord_take_append_drop (k.val + 1), expression.selectedWord_take_succ]
  simp only [hkeep, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-- A retained step in a reduced retained word is a right ascent of its retained prefix. -/
theorem selected_prefix_not_descent
    (hred : cs.IsReduced expression.selectedWord) (k : Fin word.length)
    (hkeep : expression.choiceAt k = true) :
    ¬cs.IsRightDescent (expression.prefixProd cs k.val) word[k.val] := by
  have hnext := expression.isReduced_selectedWord_take cs hred (k.val + 1)
  simp only [expression.selectedWord_take_succ, hkeep, ↓reduceIte] at hnext
  have hprevious := expression.isReduced_selectedWord_take cs hred k.val
  rw [cs.not_isRightDescent_iff, ← expression.wordProd_selectedWord_take cs k.val, hprevious.eq]
  simpa only [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
    List.length_singleton] using hnext.eq

/-- An equal step in a prefix is exactly the corresponding equal step of the subexpression. -/
theorem equalSteps_take (n : ℕ) (j : Fin (word.take n).length) :
    j ∈ equalSteps cs (expression.take n) ↔
      takePosition n j ∈ equalSteps cs expression := by
  have hj : j.val < min n word.length := by simpa only [List.length_take] using j.isLt
  have hsucc : j.val + 1 ≤ n := by omega
  have hval : j.val ≤ n := by omega
  simp only [equalSteps, Set.mem_ofPred_eq, prefixProd_take, takePosition,
    Nat.min_eq_left hsucc, Nat.min_eq_left hval]

/-- A decreasing step in a prefix is exactly the corresponding decreasing step of the
subexpression. -/
theorem negativeSteps_take (n : ℕ) (j : Fin (word.take n).length) :
    j ∈ negativeSteps cs (expression.take n) ↔
      takePosition n j ∈ negativeSteps cs expression := by
  have hj : j.val < min n word.length := by simpa only [List.length_take] using j.isLt
  have hsucc : j.val + 1 ≤ n := by omega
  have hval : j.val ≤ n := by omega
  simp only [negativeSteps, Set.mem_ofPred_eq, prefixProd_take, takePosition,
    Nat.min_eq_left hsucc, Nat.min_eq_left hval]

end Subexpression

/-- Every prefix of a distinguished subexpression is distinguished. -/
theorem IsDistinguished.take {expression : Subexpression word}
    (hd : IsDistinguished cs expression) (n : ℕ) :
    IsDistinguished cs (expression.take n) := by
  intro j
  have hj : j.val < min n word.length := by simpa only [List.length_take] using j.isLt
  have hlen : j.val < word.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hsucc : j.val + 1 ≤ n := by omega
  have hval : j.val ≤ n := by omega
  simpa only [Subexpression.prefixProd_take, Nat.min_eq_left hsucc,
    Nat.min_eq_left hval, List.getElem_take] using hd ⟨j.val, hlen⟩

/-- Every prefix of a positive subexpression is positive. -/
theorem IsPositive.take {expression : Subexpression word}
    (hp : IsPositive cs expression) (n : ℕ) :
    IsPositive cs (expression.take n) := by
  intro j
  have hj : j.val < min n word.length := by simpa only [List.length_take] using j.isLt
  have hlen : j.val < word.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hsucc : j.val + 1 ≤ n := by omega
  have hval : j.val ≤ n := by omega
  simpa only [Subexpression.prefixProd_take, Nat.min_eq_left hsucc,
    Nat.min_eq_left hval] using hp ⟨j.val, hlen⟩

end BruhatIntervals
