import SchubertCounting.Paper.CountingRankValuationNumericRanges
import SchubertCounting.Paper.CountingRankValuationScalarCacheSecond
import SchubertCounting.Paper.CountingRankValuationChoiceCacheSecond
import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Numeric comparisons 24 through 71 of the second rank-fourteen path -/

namespace Counting.RankExample.PathValuation

private theorem numeric_span_24 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 24 24 = true := by
  decide +kernel

private theorem numeric_span_48 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 48 24 = true := by
  decide +kernel

/-- All comparisons in the indicated range hold on the given scalar data. -/
theorem second_numeric_span_24 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 24 48 = true := by
  exact checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles
    rankWalkCachedOutputs.toList
    secondCachedChoices 24 24 24 numeric_span_24 numeric_span_48

end Counting.RankExample.PathValuation
