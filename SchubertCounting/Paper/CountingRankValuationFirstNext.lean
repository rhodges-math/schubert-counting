module

public import SchubertCounting.Paper.CountingRankValuationProjected
public import SchubertCounting.Paper.CountingRankValuationScalarCacheFirst
public import SchubertCounting.Paper.CountingRankValuationChoiceCacheFirst
public import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Scaled Monge and term comparisons 24 through 366 for the first path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_24 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 24 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_56 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 56 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_88 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 88 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_120 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 120 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_152 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 152 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_184 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 184 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_216 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 216 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_248 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 248 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_280 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 280 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_312 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 312 32 = true := by
  decide +kernel

/-- This interval satisfies the checked order equations and term comparisons. -/
theorem first_cached_valuation_344 :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 344 23 = true := by
  decide +kernel

end Counting.RankExample.PathValuation
