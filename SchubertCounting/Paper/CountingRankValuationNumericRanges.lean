module

public import SchubertCounting.Paper.CountingRankValuationProjected

/-! # Concatenating numerical checks on fixed scalar replay data -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- Consecutive numerical checks with the same data give the check of their union. -/
theorem checkPathScalarSpanOfAllData_append (second : Bool)
    (profiles : Array (Option ExampleProfileReading)) (outputs : List ℕ)
    (path : List ExampleChoice) (start left right : ℕ)
    (hL : checkPathScalarSpanOfAllData second profiles outputs path start left = true)
    (hR : checkPathScalarSpanOfAllData second profiles outputs path (start + left) right = true) :
    checkPathScalarSpanOfAllData second profiles outputs path start (left + right) = true := by
  unfold checkPathScalarSpanOfAllData at hL hR ⊢
  simp only [Bool.and_eq_true] at hL hR
  simp only [List.take_add, List.all_append, List.drop_drop, Bool.and_eq_true]
  exact ⟨⟨hL.1, hR.1⟩, hL.2, hR.2⟩

end Counting.RankExample.PathValuation
