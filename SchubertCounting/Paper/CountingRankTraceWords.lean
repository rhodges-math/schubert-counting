module

public import SchubertCounting.Paper.CountingRankLastDescent
public import SchubertCounting.Paper.CountingRankInterval
public import SchubertCounting.Paper.CountingRecoverDigits

/-!
# Permutation words in the rank-fourteen recurrence

Each value occupies one base-sixteen digit. The transposition, cover test,
last-descent test and internal inversion count operate on these digits.
-/

@[expose] public section

namespace Counting.RankExample.Trace

open scoped BigOperators

/-- The positions of a rank-fourteen permutation. -/
abbrev Position := Fin 14

/-- Pack a permutation in base sixteen, with its first position least significant. -/
def permWord (p : Permutation 14) : ℕ :=
  Counting.digitSum 16 (Fin.val : Position → ℕ) fun i => (p i).val

/-- Read one digit of the rank-fourteen word. -/
def wordValue (word : ℕ) (i : Position) : ℕ := word / 16 ^ i.val % 16

/-- The digit of a packed permutation is its value at that position. -/
theorem wordValue_perm (p : Permutation 14) (i : Position) :
    wordValue (permWord p) i = (p i).val :=
  Counting.digit_digitSum Fin.val_injective (by decide) (fun j => (p j).isLt.trans (by decide)) i

/-- The packed word determines the permutation. -/
theorem permWord_injective : Function.Injective permWord := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← wordValue_perm p, ← wordValue_perm q, h]

/-- Exchange two digits by removing and restoring their base-sixteen contributions. -/
def wordSwap (word : ℕ) (i j : Position) : ℕ :=
  if i = j then word else
    word - wordValue word i * 16 ^ i.val - wordValue word j * 16 ^ j.val +
      wordValue word j * 16 ^ i.val + wordValue word i * 16 ^ j.val

/-- Exchanging two digits implements the permutation's right transposition. -/
theorem wordSwap_perm (p : Permutation 14) (i j : Position) :
    wordSwap (permWord p) i j = permWord (exchange p i j) := by
  classical
  by_cases he : i = j
  · subst j
    rw [wordSwap, ite_eq_left rfl, exchange, Equiv.swap_self]
    change _ = permWord (p * 1)
    rw [mul_one]
  rw [wordSwap, ite_eq_right he, wordValue_perm, wordValue_perm]
  let tail : Finset Position := (Finset.univ.erase j).erase i
  have hsplit (f : Position → ℕ) : ∑ k, f k = (∑ k ∈ tail, f k) + f i + f j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨he, Finset.mem_univ i⟩)]
  have htail : (∑ k ∈ tail, (p k).val * 16 ^ k.val) =
      ∑ k ∈ tail, (exchange p i j k).val * 16 ^ k.val := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hki, hkj, _⟩ := Finset.mem_erase.mp hk
      |>.imp_right Finset.mem_erase.mp
    rw [exchange, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hleft : exchange p i j i = p j := by simp [exchange, Equiv.Perm.mul_apply]
  have hright : exchange p i j j = p i := by simp [exchange, Equiv.Perm.mul_apply]
  unfold permWord Counting.digitSum
  rw [hsplit (fun k => (p k).val * 16 ^ k.val),
    hsplit (fun k => (exchange p i j k).val * 16 ^ k.val), hleft, hright, ← htail]
  omega

/-- Test the gap-free cover criterion on a packed permutation. -/
def wordGap (word : ℕ) (i j : Position) : Bool :=
  decide (i < j ∧ wordValue word i < wordValue word j) &&
    (List.finRange 14).all fun k =>
      decide (i < k → k < j →
        ¬ (wordValue word i < wordValue word k ∧ wordValue word k < wordValue word j))

/-- The digit cover check agrees with the gap-free cover criterion. -/
theorem wordGap_perm (p : Permutation 14) (i j : Position) :
    wordGap (permWord p) i j = decide (gapFree p i j) := by
  rw [Bool.eq_iff_iff]
  simp only [wordGap, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    wordValue_perm, List.mem_finRange, true_implies, gapFree, and_assoc]
  rfl

/-- Test the last descent and its rightmost smaller suffix position on a packed word. -/
def wordDescent (word : ℕ) (r s : Position) : Bool :=
  decide (r < s ∧ wordValue word s < wordValue word r) &&
    (List.finRange 14).all (fun i => (List.finRange 14).all fun j =>
      decide (r < i → i < j → wordValue word i < wordValue word j)) &&
    (List.finRange 14).all fun j => decide (s < j → wordValue word r < wordValue word j)

/-- The checked descent gives the last-descent hypothesis in the Monk recurrence. -/
theorem lastDescent_of_word (p : Permutation 14) (r s : Position)
    (h : wordDescent (permWord p) r s = true) : LastDescent p r s := by
  simp only [wordDescent, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    wordValue_perm, List.mem_finRange, true_implies] at h
  simpa only [Fin.lt_def] using
    LastDescent.mk h.1.1.1 h.1.1.2 h.1.2 h.2

/-- The positions lying in the half-open interval `[a, b)`. -/
def wordIntervalPositions (a b : ℕ) : List Position :=
  (List.finRange 14).filter fun i => decide (a ≤ i.val ∧ i.val < b)

/-- Whether a pair of positions is an inversion of a packed permutation word. -/
def wordInversion (word : ℕ) (e : Position × Position) : Bool :=
  decide (e.1 < e.2 ∧ wordValue word e.2 < wordValue word e.1)

/-- Count the inversions whose two positions lie in the indicated half-open interval. -/
def wordInterval (word a b : ℕ) : ℕ :=
  let positions := wordIntervalPositions a b
  (positions ×ˢ positions).countP (wordInversion word)

/-- The digit inversion count is the inversion count used in the interval pruning theorem. -/
theorem wordInterval_perm (p : Permutation 14) (a b : ℕ) :
    wordInterval (permWord p) a b = intervalLength p a b := by
  let positions := wordIntervalPositions a b
  have hn : positions.Nodup := (List.nodup_finRange 14).filter _
  change (positions ×ˢ positions).countP (wordInversion (permWord p)) = _
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((hn.product hn).filter (wordInversion (permWord p)))]
  unfold intervalLength
  apply congrArg Finset.card
  ext ⟨i, j⟩
  simp only [List.mem_toFinset, List.mem_filter, List.mem_product, wordIntervalPositions,
    List.mem_finRange, true_and, decide_eq_true_eq, wordInversion, wordValue_perm, positions,
    intervalInversions, Finset.mem_filter, Schubert.FinPermutation.mem_inversionSet_iff, Fin.lt_def]
  omega

end Counting.RankExample.Trace
