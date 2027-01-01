module

public import SchubertCounting.Paper.CountingRankValuationReplay

/-! # The first block of the first rank-fourteen valuation replay -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- The first twenty-four updates and output rows satisfy the scaled path comparisons. -/
theorem first_valuation_start : checkPathValuationSpan false 0 24 = true := by
  decide +kernel

end Counting.RankExample.PathValuation
