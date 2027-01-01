module

public import SchubertCounting.Paper.CountingWordsSuffix
public import SchubertCounting.Paper.CountingWordsRank
public import SchubertCounting.Paper.CountingWordsRoots

/-!
# The suffix at a selected exchange: the combinatorial core

Let `word` be a reduced word of `a`, `z ≤ a`, and `s_i` a letter selected by the backwards scan
from `z`, at position `k`. Let `a₁` be the product of the letters to the right of `s_i`
(`suffixPerm`) and `z₁` the product of the selected ones among them (`suffixSelected`). The
stabilizer property of the suffix uses:

* the selected subexpression on every suffix is positive (`scan_drop_positive`);
* `z₁ ≤ a₁` (`suffixSelected_bruhatLE`);
* `s_i z₁ > z₁` (`length_simple_mul_suffixSelected`);
* `s_i z₁ ≰ a₁` (`not_simple_mul_suffixSelected_le`);
* some prefix of `z₁` contains `i` and misses `i + 1`, with exactly as many letters greater
  than `i` as the corresponding prefix of `a₁` (`exists_prefix_suffix_countAbove_eq`).

These are collected in `stabilizer_combinatorics`. The matrix statement of the stabilizer property
is derived from them with the chart description of the flag of the remaining factors.
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}

/-- The product `a₁` of the letters strictly to the right of position `k`. -/
noncomputable def suffixPerm (word : List (Fin (n - 1))) (k : ℕ) : Equiv.Perm (Fin n) :=
  (permutationCoxeterSystem n).wordProd (word.drop (k + 1))

/-- The product `z₁` of the selected letters strictly to the right of position `k`. -/
noncomputable def suffixSelected (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  ((scanSubexpr word z).drop (k + 1)).prefixProd (permutationCoxeterSystem n)
    (word.drop (k + 1)).length

/-- The selected subexpression of the scan on every suffix is positive and distinguished. -/
theorem scan_drop_positive (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (m : ℕ) :
    IsDistinguished (permutationCoxeterSystem n) ((scanSubexpr word z).drop m) ∧
      IsPositive (permutationCoxeterSystem n) ((scanSubexpr word z).drop m) :=
  drop_positive_distinguished _ ⟨(scanSubexpr_eq hred hz).2.1, (scanSubexpr_eq hred hz).2.2.1⟩ m

/-- `z₁ ≤ a₁`. -/
theorem suffixSelected_bruhatLE (hred : (permutationCoxeterSystem n).IsReduced word)
    (k : ℕ) :
    (permutationCoxeterSystem n).BruhatLE (suffixSelected word z k) (suffixPerm word k) :=
  (subexpression_subword_property _ (hred.drop (k + 1)) rfl).mpr ⟨_, rfl⟩

/-- From a selected letter on, the selected product is `s_i z₁`. -/
theorem prefixProd_drop_of_selected (k : Fin word.length) (hk : isSelected word z k = true) :
    ((scanSubexpr word z).drop k).prefixProd (permutationCoxeterSystem n)
        (word.drop k).length =
      (permutationCoxeterSystem n).simple word[k.val] * suffixSelected word z k := by
  set cs := permutationCoxeterSystem n
  set e := scanSubexpr word z
  have h1 := prefixProd_add cs e k.val (word.drop k.val).length
  have h2 := prefixProd_add cs e (k.val + 1) (word.drop (k.val + 1)).length
  have hL1 : k.val + (word.drop k.val).length = word.length := by
    simp only [List.length_drop]; omega
  have hL2 : k.val + 1 + (word.drop (k.val + 1)).length = word.length := by
    simp only [List.length_drop]; have := k.isLt; omega
  rw [hL1] at h1
  rw [hL2, e.prefixProd_succ cs k] at h2
  have hk' : e.choices[k.val]'(by rw [e.length_choices]; exact k.isLt) = true := hk
  simp only [hk', ↓reduceIte] at h2
  rw [h1, mul_assoc] at h2
  exact mul_left_cancel h2

/-- `s_i z₁ > z₁`: left multiplication by the selected letter raises the length by one. -/
theorem length_simple_mul_suffixSelected (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (k : Fin word.length) (hk : isSelected word z k = true) :
    (permutationCoxeterSystem n).length
        ((permutationCoxeterSystem n).simple word[k.val] * suffixSelected word z k) =
      (permutationCoxeterSystem n).length (suffixSelected word z k) + 1 := by
  set cs := permutationCoxeterSystem n
  set e := scanSubexpr word z
  rw [← prefixProd_drop_of_selected k hk, suffixSelected,
    length_prefixProd_of_positive cs (scan_drop_positive hred hz k.val).2,
    length_prefixProd_of_positive cs (scan_drop_positive hred hz (k.val + 1)).2]
  have hkc : k.val < e.choices.length := by rw [e.length_choices]; exact k.isLt
  have hk' : e.choices[k.val] = true := hk
  change ((e.choices.drop k.val).take _).count true =
    ((e.choices.drop (k.val + 1)).take _).count true + 1
  rw [List.take_of_length_le (by simp [e.length_choices]),
    List.take_of_length_le (by simp [e.length_choices]), List.drop_eq_getElem_cons hkc, hk',
    List.count_cons_self]

/-- `s_i z₁ ≰ a₁`, by the uniqueness of positive subexpressions. -/
theorem not_simple_mul_suffixSelected_le (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (k : Fin word.length) (hk : isSelected word z k = true) :
    ¬ (permutationCoxeterSystem n).BruhatLE
        ((permutationCoxeterSystem n).simple word[k.val] * suffixSelected word z k)
        (suffixPerm word k) := by
  set e := scanSubexpr word z
  have hkc : k.val < e.choices.length := by rw [e.length_choices]; exact k.isLt
  have hk' : e.choices[k.val] = true := hk
  rw [← prefixProd_drop_of_selected k hk]
  refine not_bruhatLE_of_head_selected _ (List.drop_eq_getElem_cons k.isLt) (hred.drop k.val)
    (e.drop k.val) (scan_drop_positive hred hz k.val) ?_
  change (e.choices.drop k.val).head? = some true
  rw [List.drop_eq_getElem_cons hkc, hk', List.head?_cons]

/-- **The rank criterion at threshold `i`.** Some prefix of `z₁` contains `i` and misses
`i + 1`, with exactly as many letters greater than `i` as the corresponding prefix of `a₁`. -/
theorem exists_prefix_suffix_countAbove_eq (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (k : Fin word.length) (hk : isSelected word z k = true) :
    ∃ p : ℕ, ((suffixSelected word z k).symm (letterLeft word[k.val])).val < p ∧
      p ≤ ((suffixSelected word z k).symm (letterRight word[k.val])).val ∧
      countAbove (suffixSelected word z k) p (letterLeft word[k.val]) =
        countAbove (suffixPerm word k) p (letterLeft word[k.val]) :=
  exists_prefix_countAbove_eq _ _ _ (suffixSelected_bruhatLE hred k)
    (length_simple_mul_suffixSelected hred hz k hk) (not_simple_mul_suffixSelected_le hred hz k hk)

/-- **The combinatorial core of the stabilizer property.** At a letter `s_i` selected by the
backwards scan, with `a₁` and `z₁` the products of the letters to its right and of the selected ones
among them: the selected subexpression on that suffix is positive, `z₁ ≤ a₁`, `s_i z₁ > z₁`,
`s_i z₁ ≰ a₁`, and some prefix of `z₁` containing `i` but not `i + 1` has as many letters greater
than `i` as the same prefix of `a₁`. -/
theorem stabilizer_combinatorics (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (k : Fin word.length) (hk : isSelected word z k = true) :
    (IsDistinguished (permutationCoxeterSystem n) ((scanSubexpr word z).drop (k.val + 1)) ∧
      IsPositive (permutationCoxeterSystem n) ((scanSubexpr word z).drop (k.val + 1))) ∧
    (permutationCoxeterSystem n).BruhatLE (suffixSelected word z k) (suffixPerm word k) ∧
    (permutationCoxeterSystem n).length
        (adjSwap word[k.val] * suffixSelected word z k) =
      (permutationCoxeterSystem n).length (suffixSelected word z k) + 1 ∧
    ¬ (permutationCoxeterSystem n).BruhatLE (adjSwap word[k.val] * suffixSelected word z k)
        (suffixPerm word k) ∧
    ∃ p : ℕ, ((suffixSelected word z k).symm (letterLeft word[k.val])).val < p ∧
      p ≤ ((suffixSelected word z k).symm (letterRight word[k.val])).val ∧
      countAbove (suffixSelected word z k) p (letterLeft word[k.val]) =
        countAbove (suffixPerm word k) p (letterLeft word[k.val]) := by
  rw [← simple_eq_adjSwap]
  exact ⟨scan_drop_positive hred hz _, suffixSelected_bruhatLE hred k,
    length_simple_mul_suffixSelected hred hz k hk, not_simple_mul_suffixSelected_le hred hz k hk,
    exists_prefix_suffix_countAbove_eq hred hz k hk⟩

end Counting
