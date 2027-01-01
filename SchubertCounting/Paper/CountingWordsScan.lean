module

public import SchubertCounting.Paper.CountingWordsCoxeter
public import SchubertCounting.BruhatIntervals.Words.Positive

/-!
# The backwards scan

Starting at `z`, scan a word backwards (§2.4). At a letter `s_i`, select the reflection and
exchange the two letters in positions `i, i + 1` if they are in decreasing order; otherwise omit
it (`scanStep`, `backwardScan`). The choices form a subexpression of the word (`scanSubexpr`).

For a reduced word of `a` and `z ≤ a`, the scan is the positive distinguished subexpression of
Marsh and Rietsch for `z` [MR04, Lemma 3.5] (`scanSubexpr_eq`): the scan ends at the identity
(`backwardScan_fst_eq_one`), the selected word is a reduced word for `z`
(`isReduced_scan_selectedWord`, `wordProd_scan_selectedWord`), and there are `ℓ(a) - ℓ(z)`
omissions (`count_false_scan`).
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- One step of the backwards scan at the letter `s_i`: select it and exchange the letters in
positions `i, i + 1` if they are in decreasing order, and omit it otherwise. -/
def scanStep (i : Fin (n - 1)) (st : Equiv.Perm (Fin n) × List Bool) :
    Equiv.Perm (Fin n) × List Bool :=
  if st.1 (letterRight i) < st.1 (letterLeft i) then (st.1 * adjSwap i, true :: st.2)
  else (st.1, false :: st.2)

/-- The backwards scan of a word starting at `z`: the final permutation and the choices, in
the order of the word (`true` for a selected letter). -/
def backwardScan (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × List Bool :=
  word.foldr scanStep (z, [])

/-- The scan of a word with one more letter in front scans the rest first. -/
theorem backwardScan_cons (i : Fin (n - 1)) (word : List (Fin (n - 1)))
    (z : Equiv.Perm (Fin n)) :
    backwardScan (i :: word) z = scanStep i (backwardScan word z) := rfl

/-- The scan makes one choice per letter. -/
theorem length_backwardScan (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    (backwardScan word z).2.length = word.length := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    rw [backwardScan_cons, scanStep]
    split_ifs <;> simp [ih]

/-- The subexpression selected by the backwards scan from `z`. -/
def scanSubexpr (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) : Subexpression word :=
  ⟨(backwardScan word z).2, length_backwardScan word z⟩

/-- For a positive distinguished subexpression, the scan of the letters from position `k` on,
started at its product, ends at its `k`th prefix and repeats its choices. -/
theorem backwardScan_drop_of_positive (word : List (Fin (n - 1)))
    (e : Subexpression word)
    (he : ∀ j : Fin word.length,
      ¬ (permutationCoxeterSystem n).IsRightDescent
        (e.prefixProd (permutationCoxeterSystem n) j.val) word[j.val])
    (k : ℕ) (hk : k ≤ word.length) :
    backwardScan (word.drop k) (e.prefixProd (permutationCoxeterSystem n) word.length) =
      (e.prefixProd (permutationCoxeterSystem n) k, e.choices.drop k) := by
  set cs := permutationCoxeterSystem n
  obtain ⟨d, rfl⟩ : ∃ d, k = word.length - d := ⟨word.length - k, by omega⟩
  induction d with
  | zero =>
    have hc : e.choices.drop word.length = [] := by simp [e.length_choices]
    simp [hc, backwardScan]
  | succ d ih =>
    by_cases hd : d < word.length
    · have hk' : word.length - (d + 1) < word.length := by omega
      set j : Fin word.length := ⟨word.length - (d + 1), hk'⟩
      have hsucc : word.length - d = j.val + 1 := by simp [j]; omega
      have hjc : j.val < e.choices.length := by rw [e.length_choices]; exact j.isLt
      rw [List.drop_eq_getElem_cons hk', backwardScan_cons, show word.length - (d + 1) + 1 =
        word.length - d by omega, ih (by omega), scanStep]
      rw [List.drop_eq_getElem_cons hjc, hsucc, e.prefixProd_succ cs j]
      have hnot := he j
      simp only [j] at hnot ⊢
      by_cases hch : e.choices[word.length - (d + 1)] = true
      · simp only [hch, ↓reduceIte]
        have hdesc : cs.IsRightDescent
            (e.prefixProd cs (word.length - (d + 1)) * cs.simple word[word.length - (d + 1)])
            word[word.length - (d + 1)] := by
          rw [cs.isRightDescent_iff_not_isRightDescent_mul, mul_assoc, cs.simple_mul_simple_self,
            mul_one]
          exact hnot
        rw [isRightDescent_iff_letters, simple_eq_adjSwap] at hdesc
        rw [simple_eq_adjSwap]
        simp only [hdesc, ↓reduceIte, mul_assoc]
        simp [adjSwap]
      · simp only [Bool.not_eq_true] at hch
        simp only [hch, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [isRightDescent_iff_letters] at hnot
        simp only [hnot, ↓reduceIte]
    · have : word.length - (d + 1) = word.length - d := by omega
      rw [this]
      exact ih (by omega)

variable {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}

/-- **The scan is the positive subexpression.** For a reduced word and `z` below its product,
the backwards scan from `z` selects the positive distinguished subexpression for `z`
[MR04, Lemma 3.5] and ends at the identity. -/
theorem scanSubexpr_eq (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word)) :
    (scanSubexpr word z).prefixProd (permutationCoxeterSystem n) word.length = z ∧
      IsDistinguished (permutationCoxeterSystem n) (scanSubexpr word z) ∧
      IsPositive (permutationCoxeterSystem n) (scanSubexpr word z) ∧
      (backwardScan word z).1 = 1 := by
  set cs := permutationCoxeterSystem n
  obtain ⟨e, ⟨hez, hdist, hpos⟩, -⟩ := positive_subexpression_unique cs hred z hz
  have hscan := backwardScan_drop_of_positive word e
    ((positive_distinguished_iff cs e).mp ⟨hdist, hpos⟩) 0 (Nat.zero_le _)
  rw [List.drop_zero, hez, Subexpression.prefixProd_zero, List.drop_zero] at hscan
  have he : scanSubexpr word z = e := by
    cases e
    simp only [scanSubexpr, hscan]
  rw [he]
  exact ⟨hez, hdist, hpos, by rw [hscan]⟩

/-- Given `z` below the product of a reduced word, the backwards scan ends at the identity. -/
theorem backwardScan_fst_eq_one (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word)) :
    (backwardScan word z).1 = 1 :=
  (scanSubexpr_eq hred hz).2.2.2

/-- The selected word of the scan is reduced. -/
theorem isReduced_scan_selectedWord (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word)) :
    (permutationCoxeterSystem n).IsReduced (scanSubexpr word z).selectedWord :=
  (scanSubexpr_eq hred hz).2.2.1.isReduced_selectedWord

/-- The selected word of the scan is a word for `z`. -/
theorem wordProd_scan_selectedWord (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word)) :
    (permutationCoxeterSystem n).wordProd (scanSubexpr word z).selectedWord = z := by
  rw [Subexpression.wordProd_selectedWord, (scanSubexpr_eq hred hz).1]

/-- **The number of omissions** of the scan is `ℓ(a) - ℓ(z)`, for a reduced word of `a`. -/
theorem count_false_scan (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word)) :
    (backwardScan word z).2.count false =
      (permutationCoxeterSystem n).length ((permutationCoxeterSystem n).wordProd word) -
        (permutationCoxeterSystem n).length z := by
  have h := (scanSubexpr word z).selectedWord_length_add_count_false
  have hsel := (isReduced_scan_selectedWord hred hz).eq
  rw [wordProd_scan_selectedWord hred hz] at hsel
  rw [hred.eq]
  change _ + (backwardScan word z).2.count false = _ at h
  omega

end Counting
