module

public import SchubertCounting.Paper.CountingRankFirstRows
public import SchubertCounting.Paper.CountingRankSecondRows
public import SchubertCounting.Paper.CountingRankLaplace

/-!
# The two rank-fourteen exponent determinants

The cofactor plans specify successive singleton pivots and then expand from
the first row of the remaining small matrices.
-/

@[expose] public section

namespace Counting.RankExample

private def firstPlan : List (Bool × ℕ) :=
  List.replicate 39 (false, 0) ++
    [(false, 2)] ++
    [(false, 1)] ++
    List.replicate 4 (false, 0) ++
    List.replicate 2 (false, 5) ++
    [(true, 3)] ++
    [(true, 7)] ++
    List.replicate 4 (false, 7)

private def secondPlan : List (Bool × ℕ) :=
  List.replicate 5 (false, 0) ++
    [(false, 1)] ++
    List.replicate 31 (false, 2) ++
    List.replicate 4 (false, 4) ++
    List.replicate 2 (false, 9) ++
    [(true, 6)] ++
    [(true, 10)] ++
    List.replicate 5 (false, 10)

/-- The determinant of the first appendix exponent matrix is two. -/
theorem first_exponent_det : (exampleExponentMatrix false).det = 2 := by
  rw [← laplaceDet_eq 60 firstPlan (exampleExponentMatrix false), first_matrix_rows]
  decide +kernel

/-- The determinant of the second appendix exponent matrix is negative one. -/
theorem second_exponent_det : (exampleExponentMatrix true).det = -1 := by
  rw [← laplaceDet_eq 60 secondPlan (exampleExponentMatrix true), second_matrix_rows]
  decide +kernel

/-- The two exponent determinants have respective absolute values two and one. -/
theorem example_weight_pair :
    (exampleExponentMatrix false).det.natAbs = 2 ∧
      (exampleExponentMatrix true).det.natAbs = 1 := by
  rw [first_exponent_det, second_exponent_det]
  decide

end Counting.RankExample
