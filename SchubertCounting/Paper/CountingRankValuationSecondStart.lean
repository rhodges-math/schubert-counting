module

public import SchubertCounting.Paper.CountingRankValuationReplay

/-! # The initial comparisons of the second rank-fourteen valuation path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- The first twenty-four choices and corresponding output orders pass the valuation check. -/
theorem second_valuation_start : checkPathValuationSpan true 0 24 = true := by
  decide +kernel

end Counting.RankExample.PathValuation
