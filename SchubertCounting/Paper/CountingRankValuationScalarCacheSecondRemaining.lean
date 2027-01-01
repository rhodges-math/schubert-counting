module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheConditions
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecond
public import SchubertCounting.Paper.CountingRankValuationChoiceCacheSecond
public import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Local scalar cache equations 88 through 411 for the second rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

private theorem local_cache_rule_88 :
    checkScalarCacheSpan true secondCachedScalarProfiles 88 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 88 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 88 32).symm.trans h

private theorem local_cache_rule_120 :
    checkScalarCacheSpan true secondCachedScalarProfiles 120 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 120 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 120 32).symm.trans h

private theorem local_cache_rule_152 :
    checkScalarCacheSpan true secondCachedScalarProfiles 152 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 152 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 152 32).symm.trans h

private theorem local_cache_rule_184 :
    checkScalarCacheSpan true secondCachedScalarProfiles 184 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 184 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 184 32).symm.trans h

private theorem local_cache_rule_216 :
    checkScalarCacheSpan true secondCachedScalarProfiles 216 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 216 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 216 32).symm.trans h

private theorem local_cache_rule_248 :
    checkScalarCacheSpan true secondCachedScalarProfiles 248 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 248 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 248 32).symm.trans h

private theorem local_cache_rule_280 :
    checkScalarCacheSpan true secondCachedScalarProfiles 280 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 280 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 280 32).symm.trans h

private theorem local_cache_rule_312 :
    checkScalarCacheSpan true secondCachedScalarProfiles 312 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 312 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 312 32).symm.trans h

private theorem local_cache_rule_344 :
    checkScalarCacheSpan true secondCachedScalarProfiles 344 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 344 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 344 32).symm.trans h

private theorem local_cache_rule_376 :
    checkScalarCacheSpan true secondCachedScalarProfiles 376 32 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 376 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 376 32).symm.trans h

private theorem local_cache_rule_408 :
    checkScalarCacheSpan true secondCachedScalarProfiles 408 4 = true := by
  have h : checkScalarCacheSpanOfData true secondCachedScalarProfiles rankWalkCachedOutputs
      secondCachedChoices 408 4 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq secondCachedChoices_eq
    secondCachedScalarProfiles 408 4).symm.trans h

/-- These scalar cache assignments satisfy the original local traversal rules. -/
theorem second_scalar_cache_span_88 :
    checkScalarCacheSpan true secondCachedScalarProfiles 88 324 = true := by
  have h152 : checkScalarCacheSpan true secondCachedScalarProfiles 88 64 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 32 32
      local_cache_rule_88 local_cache_rule_120
  have h184 : checkScalarCacheSpan true secondCachedScalarProfiles 88 96 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 64 32
      h152 local_cache_rule_152
  have h216 : checkScalarCacheSpan true secondCachedScalarProfiles 88 128 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 96 32
      h184 local_cache_rule_184
  have h248 : checkScalarCacheSpan true secondCachedScalarProfiles 88 160 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 128 32
      h216 local_cache_rule_216
  have h280 : checkScalarCacheSpan true secondCachedScalarProfiles 88 192 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 160 32
      h248 local_cache_rule_248
  have h312 : checkScalarCacheSpan true secondCachedScalarProfiles 88 224 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 192 32
      h280 local_cache_rule_280
  have h344 : checkScalarCacheSpan true secondCachedScalarProfiles 88 256 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 224 32
      h312 local_cache_rule_312
  have h376 : checkScalarCacheSpan true secondCachedScalarProfiles 88 288 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 256 32
      h344 local_cache_rule_344
  have h408 : checkScalarCacheSpan true secondCachedScalarProfiles 88 320 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 88 288 32
      h376 local_cache_rule_376
  exact checkScalarCacheSpan_append true secondCachedScalarProfiles 88 320 4
    h408 local_cache_rule_408

end Counting.RankExample.PathValuation
