import SchubertCounting.Paper.CountingRankLabelCodes
import SchubertCounting.Paper.CountingRankFirstRows

/-! # The bounded roots and exponent rows of the first rank-fourteen label -/

namespace Counting.RankExample

/-- The first traversed exponent matrix satisfies the required label bound. -/
theorem first_example_exponents_bounded :
    ∀ i j : Fin 60, |exampleExponentMatrix false i j| ≤ (45 : ℤ) := by
  rw [first_matrix_rows]
  decide +kernel

end Counting.RankExample
