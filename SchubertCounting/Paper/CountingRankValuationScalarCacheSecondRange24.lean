module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheConditions
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecond
public import SchubertCounting.Paper.CountingRankValuationChoiceCacheSecond
public import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Local scalar cache equations 24 through 87 for the second rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

private theorem local_cache_rule_24 :
    checkScalarCacheSpan true secondCachedScalarProfiles 24 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 24 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 24 32).symm.trans h

private theorem local_cache_rule_56 :
    checkScalarCacheSpan true secondCachedScalarProfiles 56 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 56 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 56 32).symm.trans h

/-- These scalar cache assignments satisfy the original local traversal rules. -/
theorem second_scalar_cache_span_24 :
    checkScalarCacheSpan true secondCachedScalarProfiles 24 64 = true := by
  exact checkScalarCacheSpan_append true secondCachedScalarProfiles 24 32 32
    local_cache_rule_24 local_cache_rule_56

end Counting.RankExample.PathValuation
