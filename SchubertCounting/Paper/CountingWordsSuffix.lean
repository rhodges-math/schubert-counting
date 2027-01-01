module

public import SchubertCounting.Paper.CountingWordsScan
public import SchubertCounting.BruhatIntervals.Words.Prefix

/-!
# Suffixes of the positive subexpression

The facts about suffixes used for the stabilizer property of the suffix at a selected
exchange. Let `e` be the positive
distinguished subexpression of a reduced word for `z`.

* The selected subexpression on any suffix is positive (`drop_positive_distinguished`): its
  selected prefixes multiply length-additively with the preceding selections
  (`length_prefixProd_add`), so a right descent of a selected prefix inside the suffix would be a
  right descent of the full selected prefix.
* At a selected letter `s_i`, let `a₁` be the product of the word to its right and `z₁` that of
  its selected subword. Then `z₁ ≤ a₁` (`suffix_bruhatLE`), `s_i z₁ > z₁`
  (`length_simple_mul_suffix`), and `s_i z₁ ≰ a₁` (`not_simple_mul_suffix_bruhatLE`). The last
  uses the uniqueness of positive subexpressions [MR04, Lemma 3.5]: otherwise omitting `s_i`
  and continuing with the positive subexpression for `s_i z₁` in the suffix would give a second
  positive subexpression for `s_i z₁` on the word starting at `s_i`.
-/

@[expose] public section

namespace Counting

open BruhatIntervals

section Coxeter

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
variable {word : List S}

/-- The factors of a suffix subexpression are the corresponding suffix of the factors. -/
theorem factors_drop (e : Subexpression word) (m : ℕ) :
    (e.drop m).factors cs = (e.factors cs).drop m := by
  simp only [Subexpression.factors, Subexpression.drop, ← List.map_drop, List.zip,
    List.drop_zipWith]

/-- A prefix of length `m + j` is the prefix of length `m` times the `j`th prefix of the suffix
subexpression after `m`. -/
theorem prefixProd_add (e : Subexpression word) (m j : ℕ) :
    e.prefixProd cs (m + j) = e.prefixProd cs m * (e.drop m).prefixProd cs j := by
  simp only [Subexpression.prefixProd, factors_drop, List.take_add, List.prod_append]

/-- A prefix product has length at most the number of selections in it. -/
theorem length_prefixProd_le (e : Subexpression word) (j : ℕ) :
    cs.length (e.prefixProd cs j) ≤ (e.choices.take j).count true := by
  rw [← e.wordProd_selectedWord_take cs j]
  refine (cs.length_wordProd_le _).trans (le_of_eq ?_)
  rw [Subexpression.selectedWord_length_eq_count]
  rfl

/-- Along a positive subexpression, a prefix product has length the number of selections in
it. -/
theorem length_prefixProd_of_positive {e : Subexpression word} (he : IsPositive cs e) (j : ℕ) :
    cs.length (e.prefixProd cs j) = (e.choices.take j).count true := by
  rw [← e.wordProd_selectedWord_take cs j,
    (e.isReduced_selectedWord_take cs he.isReduced_selectedWord j).eq,
    Subexpression.selectedWord_length_eq_count]
  rfl

/-- Along a positive subexpression, the selected prefixes inside a suffix multiply
length-additively with the preceding selections. -/
theorem length_prefixProd_add {e : Subexpression word} (he : IsPositive cs e) (m j : ℕ) :
    cs.length (e.prefixProd cs m * (e.drop m).prefixProd cs j) =
      cs.length (e.prefixProd cs m) + cs.length ((e.drop m).prefixProd cs j) := by
  have h1 := length_prefixProd_of_positive cs he (m + j)
  have h2 := length_prefixProd_of_positive cs he m
  have h3 := length_prefixProd_le cs (e.drop m) j
  have h4 := cs.length_mul_le (e.prefixProd cs m) ((e.drop m).prefixProd cs j)
  rw [prefixProd_add] at h1
  rw [List.take_add, List.count_append] at h1
  change _ ≤ ((e.choices.drop m).take j).count true at h3
  omega

/-- If `ℓ(xy) = ℓ(x) + ℓ(y)`, a right descent of `y` is a right descent of `xy`. -/
theorem isRightDescent_mul_of_length_add {x y : W} {i : S}
    (hxy : cs.length (x * y) = cs.length x + cs.length y) (hy : cs.IsRightDescent y i) :
    cs.IsRightDescent (x * y) i := by
  have h := cs.length_mul_le x (y * cs.simple i)
  rw [CoxeterSystem.IsRightDescent] at hy ⊢
  rw [mul_assoc]
  omega

/-- **The selected subexpression on any suffix is positive**: no letter of the suffix is a right
descent of the selected prefix of the suffix to its left. -/
theorem drop_no_descent {e : Subexpression word}
    (he : ∀ j : Fin word.length, ¬ cs.IsRightDescent (e.prefixProd cs j.val) word[j.val])
    (m : ℕ) (j : Fin (word.drop m).length) :
    ¬ cs.IsRightDescent ((e.drop m).prefixProd cs j.val) (word.drop m)[j.val] := by
  intro hdesc
  have hpos := ((positive_distinguished_iff cs e).mpr he).2
  have hj : m + j.val < word.length := by
    have := j.isLt
    simp only [List.length_drop] at this
    omega
  have h := isRightDescent_mul_of_length_add cs (length_prefixProd_add cs hpos m j.val) hdesc
  rw [← prefixProd_add, List.getElem_drop] at h
  exact he ⟨m + j.val, hj⟩ h

/-- The selected subexpression on any suffix is positive and distinguished. -/
theorem drop_positive_distinguished {e : Subexpression word}
    (he : IsDistinguished cs e ∧ IsPositive cs e) (m : ℕ) :
    IsDistinguished cs (e.drop m) ∧ IsPositive cs (e.drop m) :=
  (positive_distinguished_iff cs _).mpr
    (drop_no_descent cs ((positive_distinguished_iff cs e).mp he) m)

/-- A positive distinguished subexpression of a reduced word `s_i ⋯` that selects its first
letter has a product not below the product of the remaining letters: otherwise omitting `s_i`
gives a second positive distinguished subexpression with the same product. -/
theorem not_bruhatLE_of_head_selected {word' rest : List S} {i : S}
    (hw : word' = i :: rest) (hred : cs.IsReduced word') (α : Subexpression word')
    (hα : IsDistinguished cs α ∧ IsPositive cs α) (hhead : α.choices.head? = some true) :
    ¬ cs.BruhatLE (α.prefixProd cs word'.length) (cs.wordProd rest) := by
  subst hw
  intro hle
  set u := α.prefixProd cs (i :: rest).length
  have hrest : cs.IsReduced rest := by simpa using hred.drop 1
  obtain ⟨f, ⟨hfu, hfd, hfp⟩, -⟩ := positive_subexpression_unique cs hrest u hle
  have hfno := (positive_distinguished_iff cs f).mp ⟨hfd, hfp⟩
  set β := f.cons i false
  have hβ : IsDistinguished cs β ∧ IsPositive cs β := by
    refine (positive_distinguished_iff cs β).mpr fun j => ?_
    rcases j with ⟨_ | j, hj⟩
    · simp only [Subexpression.prefixProd_zero, List.getElem_cons_zero]
      rw [CoxeterSystem.IsRightDescent, one_mul, cs.length_simple, cs.length_one]
      omega
    · rw [Subexpression.prefixProd_cons_succ]
      simpa using hfno ⟨j, by simpa using hj⟩
  have hβu : β.prefixProd cs (i :: rest).length = u := by
    rw [List.length_cons, Subexpression.prefixProd_cons_succ]
    simpa using hfu
  have hle' : cs.BruhatLE u (cs.wordProd (i :: rest)) :=
    (subexpression_subword_property cs hred rfl).mpr ⟨α, rfl⟩
  obtain ⟨g, -, hg⟩ := positive_subexpression_unique cs hred u hle'
  have hαβ : α = β := (hg α ⟨rfl, hα⟩).trans (hg β ⟨hβu, hβ⟩).symm
  rw [hαβ] at hhead
  simp [β, Subexpression.cons] at hhead

end Coxeter

end Counting
