module

public import SchubertCounting.Paper.CountingRankLabelCodes
public import SchubertCounting.Paper.CountingRankFirstRows

/-! # The bounded roots and exponent rows of the first rank-fourteen label -/

@[expose] public section

namespace Counting.RankExample

/-- The first traversed exponent matrix satisfies the required label bound. -/
theorem first_example_exponents_bounded :
    ∀ i j : Fin 60, |exampleExponentMatrix false i j| ≤ (45 : ℤ) := by
  rw [first_matrix_rows]
  decide +kernel

end Counting.RankExample
