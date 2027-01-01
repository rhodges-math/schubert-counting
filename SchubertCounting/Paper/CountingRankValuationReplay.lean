module

public import SchubertCounting.Paper.CountingRankValuations

/-! # Composing bounded checks of the rank-fourteen valuation replay -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- Consecutive checks can be combined without evaluating their results again. -/
theorem checkPathValuationSpan_append (second : Bool) (start left right : ℕ)
    (hL : checkPathValuationSpan second start left = true)
    (hR : checkPathValuationSpan second (start + left) right = true) :
    checkPathValuationSpan second start (left + right) = true := by
  unfold checkPathValuationSpan at hL hR ⊢
  cases hp : pathProfiles second with
  | none => simp [hp] at hL
  | some profiles =>
    cases hc : decodeChoices exampleUpdates (pathDigits second) with
    | none => simp [hp, hc] at hL
    | some path =>
      simp only [hp, hc, Bool.and_eq_true] at hL hR
      simp only [List.take_add, List.all_append, List.drop_drop, Bool.and_eq_true]
      exact ⟨⟨hL.1, hR.1⟩, hL.2, hR.2⟩

private theorem path_length_of_decode (second : Bool) {path : List ExampleChoice}
    (hp : decodeChoices exampleUpdates (pathDigits second) = some path) : path.length = 367 := by
  have hm : pathDigits second ∈ [exampleDigits, secondDigits] := by
    cases second <;> simp [pathDigits]
  have h := List.all_eq_true.1 example_path_counts _ hm
  rw [hp] at h
  exact (of_decide_eq_true h).1

/-- A successful check covering the 367 update equations and 105 outputs
certifies all comparisons for the decoded path. -/
theorem checkedPathValuations_of_span (second : Bool)
    (h : checkPathValuationSpan second 0 367 = true) : CheckedValuationPath second := by
  apply checkedPathValuations
  unfold checkPathValuationSpan at h
  unfold checkPathValuations checkValuationData
  cases hp : pathProfiles second with
  | none => simp [hp] at h
  | some profiles =>
    cases hc : decodeChoices exampleUpdates (pathDigits second) with
    | none => simp [hp, hc] at h
    | some path =>
      have hOut : exampleOutputs.zipIdx.length ≤ 367 := by
        rw [List.length_zipIdx, example_update_counts.2.2.2]
        decide
      simp only [hp, hc, List.drop_zero, List.take_of_length_le hOut,
        List.take_of_length_le (path_length_of_decode second hc).le] at h
      simpa only [hp, hc] using h

end Counting.RankExample.PathValuation
