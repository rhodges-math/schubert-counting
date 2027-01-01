module

public import SchubertCounting.Paper.CountingRankInterval
public import SchubertCounting.Paper.CountingRankDivDepth
public import SchubertCounting.SchubertPolynomials.Stability.Divided

/-!
# The consecutive-interval pruning rule

A Schubert polynomial admits a nonzero sequence of internal divided differences
of length exactly the internal inversion count. The product bound then rules out
every output whose internal inversion count exceeds the sum of the input counts.
-/

@[expose] public section

namespace Counting.RankExample

open SchubertPolynomial FinitaryPerm Schubert.FinPermutation MvPolynomial
open scoped Classical BigOperators

variable {n : ℕ}

/-- Positive letters whose two adjacent positions lie in the half-open interval. -/
def internalLetter (a b : ℕ) (i : ℕ+) : Prop := a < (i : ℕ) ∧ (i : ℕ) < b

private theorem divided_finite (p : Schubert.FinPermutation n) (d : AdjacentPosition n) :
    dividedDifference ℤ (adjacentLetter d) (schubert ℤ (ofFinite n p)) =
      if p.HasDescent d.left then schubert ℤ (ofFinite n (p.rightAdjacentSwap d)) else 0 := by
  rw [divided_schubert, hasDescent_ofFinite_adjacent, ofFinite_rightAdjacentSwap]

/-- Every word of more than the internal inversion count annihilates the polynomial. -/
theorem schubert_internal_depth (p : Schubert.FinPermutation n) {a b : ℕ} (hb : b ≤ n) :
    DivDepth (internalLetter a b) (intervalLength p a b + 1)
      (schubert ℤ (ofFinite n p)) := by
  have h : ∀ k (q : Schubert.FinPermutation n), intervalLength q a b = k →
      DivDepth (internalLetter a b) (k + 1) (schubert ℤ (ofFinite n q)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hq i hi
      obtain ⟨ha, hib⟩ := hi
      let d := AdjacentPosition.endingAt ⟨(i : ℕ), hib.trans_le hb⟩ i.pos
      have he : adjacentLetter d = i := by
        apply PNat.eq
        change (i : ℕ) - 1 + 1 = (i : ℕ)
        exact Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)
      have hdl : a ≤ d.left.val := by change a ≤ (i : ℕ) - 1; omega
      have hdr : d.right.val < b := by
        rw [AdjacentPosition.right_val]
        change (i : ℕ) - 1 + 1 < b
        omega
      rw [← he, divided_finite]
      split_ifs with hd
      · have hlen := intervalLength_swap q d hdl hdr hd
        rw [hq] at hlen
        simpa only [hlen] using ih _ (by omega) (q.rightAdjacentSwap d) rfl
      · exact DivDepth.zero _
  exact h _ p rfl

/-- Sorting the interval gives a surviving word of exactly its inversion length. -/
theorem exists_internal_word (p : Schubert.FinPermutation n) (a b : ℕ) :
    ∃ word : List ℕ+, word.length = intervalLength p a b ∧
      (∀ i ∈ word, internalLetter a b i) ∧
      wordDividedDifference ℤ word (schubert ℤ (ofFinite n p)) ≠ 0 := by
  have h : ∀ k (q : Schubert.FinPermutation n), intervalLength q a b = k →
      ∃ word : List ℕ+, word.length = k ∧ (∀ i ∈ word, internalLetter a b i) ∧
        wordDividedDifference ℤ word (schubert ℤ (ofFinite n q)) ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hq
      by_cases hzero : k = 0
      · exact ⟨[], hzero.symm, by simp, schubert_ne_zero _⟩
      obtain ⟨d, hleft, hright, hd⟩ := exists_internal_descent q a b (by omega)
      have hlen := intervalLength_swap q d hleft hright hd
      rw [hq] at hlen
      obtain ⟨word, hword, hletters, hsurvives⟩ := ih _ (by omega) (q.rightAdjacentSwap d) rfl
      refine ⟨word ++ [adjacentLetter d], by simpa only [List.length_append,
        List.length_singleton, hword] using hlen, ?_, ?_⟩
      · intro i hi
        rw [List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact hletters i hi
        · exact ⟨by change a < d.left.val + 1; omega, hright⟩
      · rw [wordDividedDifference_append, wordDividedDifference_cons, wordDividedDifference_nil,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, divided_finite,
          ite_eq_left hd]
        exact hsurvives
  exact h _ p rfl

private theorem word_schubert_or_zero (word : List ℕ+) (p : FinitaryPerm ℕ+) :
    wordDividedDifference ℤ word (schubert ℤ p) = 0 ∨
      wordDividedDifference ℤ word (schubert ℤ p) =
        schubert ℤ (p * wordProduct word.reverse) := by
  induction word with
  | nil => right; simp
  | cons i word ih =>
    rw [wordDividedDifference_cons, LinearMap.comp_apply]
    rcases ih with hzero | hschubert
    · rw [hzero, map_zero]
      exact Or.inl rfl
    · rw [hschubert, divided_schubert]
      split
      · right
        rw [List.reverse_cons, wordProduct_append, wordProduct_cons, wordProduct_nil, mul_one,
          mul_assoc]
      · exact Or.inl rfl

private theorem word_extract (word : List ℕ+) (W : FinitaryPerm ℕ+)
    (hw : wordDividedDifference ℤ word (schubert ℤ W) ≠ 0) (v : FinitaryPerm ℕ+) :
    ((schubertFunctional ℤ (W * wordProduct word.reverse)).comp (wordDividedDifference ℤ word))
      (schubert ℤ v) = if v = W then 1 else 0 := by
  rw [LinearMap.comp_apply]
  by_cases he : v = W
  · subst v
    rcases word_schubert_or_zero word W with hzero | ha
    · exact (hw hzero).elim
    rw [ha, schubertFunctional_schubert, ite_eq_left rfl, ite_eq_left rfl]
  · rcases word_schubert_or_zero word v with hzero | ha
    · rw [hzero, map_zero, ite_eq_right he]
    · have hne : W * wordProduct word.reverse ≠ v * wordProduct word.reverse := fun h =>
        he (mul_right_cancel h.symm)
      rw [ha, schubertFunctional_schubert, ite_eq_right hne, ite_eq_right he]

private theorem coefficient_zero_of_functional (P Q W : FinitaryPerm ℕ+)
    (G : MvPolynomial ℕ+ ℤ →ₗ[ℤ] ℤ) (hg : ∀ v, G (schubert ℤ v) = if v = W then 1 else 0)
    (hz : G (schubert ℤ P * schubert ℤ Q) = 0) : structureConst P Q W = 0 := by
  let coeffs := structureCoefficients ℤ P Q
  rw [← schubert_mul_expansion P Q, map_sum] at hz
  change (∑ v ∈ coeffs.support, G (coeffs v • schubert ℤ v)) = 0 at hz
  simp_rw [map_smul, hg, smul_eq_mul, mul_ite, mul_one, mul_zero] at hz
  rw [Finset.sum_eq_single W] at hz
  · simpa [structureConst, coeffs] using hz
  · intro v _ hne
    exact ite_eq_right hne
  · intro hnot
    have he : coeffs W = 0 := by simpa [Finsupp.mem_support_iff] using hnot
    simp [he]

/-- The coefficient vanishes when the output has too many inversions in a consecutive interval. -/
theorem interval_prune (p q w : Permutation n) {a b : ℕ} (hb : b ≤ n)
    (hgap : intervalLength p a b + intervalLength q a b < intervalLength w a b) :
    coefficient p q w = 0 := by
  obtain ⟨word, hlen, hword, hw⟩ := exists_internal_word w a b
  have hp := (schubert_internal_depth (a := a) p hb).mul (schubert_internal_depth (a := a) q hb)
  have hkill := (hp.mono (by omega : intervalLength p a b + 1 +
    (intervalLength q a b + 1) - 1 ≤ word.length)).word_eq_zero word rfl hword
  apply coefficient_zero_of_functional _ _ _ _ (word_extract word _ hw)
  rw [LinearMap.comp_apply, hkill, map_zero]

end Counting.RankExample
