module

public import SchubertCounting.Paper.CountingRankTraceTerms
public import SchubertCounting.Paper.CountingRankPruning

/-!
# Checking a compact rank-fourteen Monk recurrence trace

A link either supplies an interval forcing its coefficient to zero or names
a smaller checked row. The integer attached to a row is checked against the
signed sum of all links, and the checks can be split into contiguous spans.
-/

@[expose] public section

namespace Counting.RankExample.Trace

/-- The two numerical arrays of permutation words and packed recurrence rows. -/
structure Table where
  /-- Look up a packed permutation by its index. -/
  words : ℕ → ℕ
  /-- Look up a packed recurrence row by its index. -/
  rows : ℕ → ℕ

/-- The permutation words, witnesses and value of one recurrence row. -/
structure Row where
  /-- The first factor's packed permutation word. -/
  left : ℕ
  /-- The second factor's packed permutation word. -/
  right : ℕ
  /-- The last descent, with 15 indicating the identity case. -/
  descent : ℕ
  /-- The rightmost suffix position of smaller value. -/
  smaller : ℕ
  /-- The claimed integral coefficient. -/
  value : ℤ
  /-- The consecutive fourteen-bit links to the terms of the recurrence. -/
  links : ℕ

/-- Decode the fixed-width row header and leave the links as a single integer. -/
def Table.row (t : Table) (i : ℕ) : Row :=
  let data := t.rows i
  ⟨t.words (data % 4096), t.words (data / 4096 % 4096),
    data / 16777216 % 16, data / 268435456 % 16,
    (data / 4294967296 % 16 : ℕ), data / 68719476736⟩

/-- The value of one link of a recurrence term: a code below `256` names an interval whose
inversion counts force the coefficient to vanish, and a larger code names an earlier row with
the same two factors, whose value is taken. -/
def linkValue (t : Table) (w index : ℕ) (term : SignedTerm ℕ) (code : ℕ) :
    Option ℤ :=
  if code < 256 then
    let a := code / 16
    let b := code % 16
    if b ≤ 14 ∧ wordInterval term.left a b + wordInterval term.right a b < wordInterval w a b
      then some 0 else none
  else
    let j := code - 256
    let child := t.row j
    if j < index ∧ child.left = term.left ∧ child.right = term.right then some child.value else none

/-- The signed sum of the link values of a list of terms, reading one fourteen-bit link per term;
this fails unless the links are used up exactly. -/
def sumLinks (read : SignedTerm ℕ → ℕ → Option ℤ) : List (SignedTerm ℕ) → ℕ → Option ℤ
  | [], code => if code = 0 then some 0 else none
  | term :: terms, code => do
    let value ← read term (code % 16384)
    let rest ← sumLinks read terms (code / 16384)
    some (term.sign * value + rest)

/-- Check one row of the numerical recurrence. -/
def checkRow (t : Table) (w index : ℕ) : Bool :=
  let row := t.row index
  if row.descent = 15 then
    decide (row.right = permWord 1 ∧ row.value = (if row.left = w then 1 else 0))
  else
    let r := Fin.ofNat 14 row.descent
    let s := Fin.ofNat 14 row.smaller
    wordDescent row.right r s &&
      decide (sumLinks (linkValue t w index) (wordTerms row.left row.right r s) row.links =
        some row.value)

/-- A sound row gives its claimed coefficient for the represented pair of permutations. -/
def RowSound (t : Table) (w : Permutation 14) (i : ℕ) : Prop :=
  ∀ p q : Permutation 14, permWord p = (t.row i).left → permWord q = (t.row i).right →
    (t.row i).value = coefficient p q w

private theorem checked_some {P : Prop} [Decidable P] {target value : ℤ}
    (h : (if P then some target else none) = some value) : P ∧ value = target := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h
    exact ⟨hp, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hp] at h
    contradiction

private theorem linkValue_sound (t : Table) (w : Permutation 14)
    {index : ℕ} (hPrior : ∀ j < index, RowSound t w j)
    (term : SignedTerm (Permutation 14)) (code : ℕ) {value : ℤ}
    (h : linkValue t (permWord w) index (term.map permWord) code = some value) :
    value = coefficient term.left term.right w := by
  by_cases hcode : code < 256
  · have hsmall :
        (code % 16 ≤ 14 ∧
          wordInterval (permWord term.left) (code / 16) (code % 16) +
            wordInterval (permWord term.right) (code / 16) (code % 16) <
            wordInterval (permWord w) (code / 16) (code % 16)) ∧ value = 0 := by
      rw [linkValue, ite_eq_left hcode] at h
      exact checked_some h
    exact hsmall.2.trans (interval_prune term.left term.right w hsmall.1.1
      (by simpa only [wordInterval_perm] using hsmall.1.2)).symm
  · have href :
        (code - 256 < index ∧
          (t.row (code - 256)).left = permWord term.left ∧
            (t.row (code - 256)).right = permWord term.right) ∧
          value = (t.row (code - 256)).value := by
      rw [linkValue, ite_eq_right hcode] at h
      exact checked_some h
    exact href.2.trans (hPrior _ href.1.1 term.left term.right href.1.2.1.symm href.1.2.2.symm)

private theorem sumLinks_sound (w : Permutation 14) (read : SignedTerm ℕ → ℕ → Option ℤ)
    (hRead : ∀ (term : SignedTerm (Permutation 14)) code value,
      read (term.map permWord) code = some value →
      value = coefficient term.left term.right w)
    (terms : List (SignedTerm (Permutation 14))) (code : ℕ) {value : ℤ}
    (h : sumLinks read (terms.map (SignedTerm.map permWord)) code = some value) :
    value = (terms.map (permContribution w)).sum := by
  induction terms generalizing code value with
  | nil =>
    simp only [List.map_nil, sumLinks] at h
    split at h
    · exact (Option.some.inj h).symm
    · simp at h
  | cons term terms ih =>
    cases hr : read (term.map permWord) (code % 16384) with
    | none => simp [sumLinks, hr] at h
    | some termValue =>
      cases hs : sumLinks read (terms.map (SignedTerm.map permWord)) (code / 16384) with
      | none => simp [sumLinks, hr, hs] at h
      | some tail =>
        have he : (term.map permWord).sign * termValue + tail = value := by
          simpa [sumLinks, hr, hs] using h
        change term.sign * termValue + tail = value at he
        rw [← he, hRead _ _ _ hr, ih _ hs]
        rfl

/-- If the earlier rows are sound, the row check certifies the coefficient of this row. -/
theorem rowSound_of_check (t : Table) (w : Permutation 14) {i : ℕ}
    (hPrior : ∀ j < i, RowSound t w j) (hCheck : checkRow t (permWord w) i = true) :
    RowSound t w i := by
  intro p q hp hq
  by_cases hBase : (t.row i).descent = 15
  · simp only [checkRow, ite_eq_left hBase, decide_eq_true_eq] at hCheck
    obtain ⟨hId, hValue⟩ := hCheck
    have eqId : q = 1 := permWord_injective (hq.trans hId)
    rw [eqId, coefficient_identity]
    by_cases he : p = w
    · have hword : (t.row i).left = permWord w := hp.symm.trans (congrArg permWord he)
      simpa only [ite_eq_left hword, ite_eq_left he] using hValue
    · have hword : (t.row i).left ≠ permWord w := fun e => he (permWord_injective (hp.trans e))
      simpa only [ite_eq_right hword, ite_eq_right he] using hValue
  · simp only [checkRow, ite_eq_right hBase, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    obtain ⟨hDescent, hSum⟩ := hCheck
    let r := Fin.ofNat 14 (t.row i).descent
    let s := Fin.ofNat 14 (t.row i).smaller
    have hDescent' : LastDescent q r s :=
      lastDescent_of_word q r s (by simpa only [hq] using hDescent)
    have hSum' : sumLinks (linkValue t (permWord w) i)
        (wordTerms (t.row i).left (t.row i).right r s) (t.row i).links = some (t.row i).value :=
      hSum
    rw [← hp, ← hq, wordTerms_perm] at hSum'
    rw [coefficient_permTerms p q w r s hDescent']
    exact sumLinks_sound w _ (fun term code _ => linkValue_sound t w hPrior term code) _ _ hSum'

/-- Boolean check of a contiguous span, used for independent kernel evaluations. -/
def scanSpan (t : Table) (w lo count : ℕ) : Bool :=
  (List.range' lo count).all (checkRow t w)

/-- Each row in the indicated span passes the check. -/
def CheckedSpan (t : Table) (w lo count : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < lo + count → checkRow t w i = true

/-- A successful closed scan certifies its span. -/
theorem checkedSpan_of_scan {t : Table} {w lo count : ℕ}
    (h : scanSpan t w lo count = true) : CheckedSpan t w lo count := by
  intro i hlo hhi
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

/-- Contiguous checked spans combine without computing any of their row checks again. -/
theorem CheckedSpan.append {t : Table} {w lo a b : ℕ}
    (h₁ : CheckedSpan t w lo a) (h₂ : CheckedSpan t w (lo + a) b) :
    CheckedSpan t w lo (a + b) := by
  intro i hl hh
  by_cases hi : i < lo + a
  · exact h₁ i hl hi
  · exact h₂ i (by omega) (by omega)

/-- All rows of a checked initial span give sound Schubert product coefficients. -/
theorem rowSound_of_span {t : Table} {w : Permutation 14} {count i : ℕ}
    (h : CheckedSpan t (permWord w) 0 count) (hi : i < count) : RowSound t w i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    exact rowSound_of_check t w (fun j hj => ih j hj (hj.trans hi))
      (h i (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi))

end Counting.RankExample.Trace
