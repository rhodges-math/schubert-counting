module

public import SchubertCounting.Paper.CountingRankTraceData

/-!
# Endpoint spans of the rank-fourteen Monk recurrence

These two spans certify the start and the end of the packed recurrence table.
-/

@[expose] public section

namespace Counting.RankExample.Trace

/-- The first sixty-four rows satisfy the recurrence checks. -/
theorem rankTraceFirst : CheckedSpan rankTrace rankTraceWords.2.2 0 64 :=
  checkedSpan_of_scan (by decide +kernel)

/-- The last sixty-four rows satisfy the recurrence checks. -/
theorem rankTraceLast : CheckedSpan rankTrace rankTraceWords.2.2 8476 64 :=
  checkedSpan_of_scan (by decide +kernel)

end Counting.RankExample.Trace
