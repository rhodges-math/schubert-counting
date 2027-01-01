module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheConditions
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecond

/-! # The first local recurrence equations of the second scalar profile cache -/

@[expose] public section

namespace Counting.RankExample.PathValuation

private theorem second_scalar_cache_0_12 :
    checkScalarCacheSpan true secondCachedScalarProfiles 0 12 = true := by
  decide +kernel

private theorem second_scalar_cache_12_24 :
    checkScalarCacheSpan true secondCachedScalarProfiles 12 12 = true := by
  decide +kernel

/-- The first twenty-four local assignments agree with the original traversal. -/
theorem second_scalar_cache_span_0 :
    checkScalarCacheSpan true secondCachedScalarProfiles 0 24 = true :=
  checkScalarCacheSpan_append true secondCachedScalarProfiles 0 12 12
    second_scalar_cache_0_12 second_scalar_cache_12_24

end Counting.RankExample.PathValuation
