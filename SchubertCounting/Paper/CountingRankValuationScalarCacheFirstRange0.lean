module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheConditions
public import SchubertCounting.Paper.CountingRankValuationScalarCacheFirst
public import SchubertCounting.Paper.CountingRankValuationChoiceCacheFirst
public import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Local scalar cache equations 0 through 411 for the first rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

private theorem local_rule_0 :
    checkScalarCacheSpan false firstCachedScalarProfiles 0 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 0 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 0 32).symm.trans h

private theorem local_rule_32 :
    checkScalarCacheSpan false firstCachedScalarProfiles 32 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 32 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 32 32).symm.trans h

private theorem local_rule_64 :
    checkScalarCacheSpan false firstCachedScalarProfiles 64 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 64 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 64 32).symm.trans h

private theorem local_rule_96 :
    checkScalarCacheSpan false firstCachedScalarProfiles 96 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 96 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 96 32).symm.trans h

private theorem local_rule_128 :
    checkScalarCacheSpan false firstCachedScalarProfiles 128 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 128 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 128 32).symm.trans h

private theorem local_rule_160 :
    checkScalarCacheSpan false firstCachedScalarProfiles 160 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 160 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 160 32).symm.trans h

private theorem local_rule_192 :
    checkScalarCacheSpan false firstCachedScalarProfiles 192 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 192 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 192 32).symm.trans h

private theorem local_rule_224 :
    checkScalarCacheSpan false firstCachedScalarProfiles 224 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 224 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 224 32).symm.trans h

private theorem local_rule_256 :
    checkScalarCacheSpan false firstCachedScalarProfiles 256 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 256 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 256 32).symm.trans h

private theorem local_rule_288 :
    checkScalarCacheSpan false firstCachedScalarProfiles 288 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 288 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 288 32).symm.trans h

private theorem local_rule_320 :
    checkScalarCacheSpan false firstCachedScalarProfiles 320 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 320 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 320 32).symm.trans h

private theorem local_rule_352 :
    checkScalarCacheSpan false firstCachedScalarProfiles 352 32 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 352 32 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 352 32).symm.trans h

private theorem local_rule_384 :
    checkScalarCacheSpan false firstCachedScalarProfiles 384 28 = true := by
  have h : checkScalarCacheSpanOfData false firstCachedScalarProfiles rankWalkCachedOutputs
      firstCachedChoices 384 28 = true := by
    decide +kernel
  exact (checkScalarCacheSpanOfData_eq rankWalkCachedOutputs_eq firstCachedChoices_eq
    firstCachedScalarProfiles 384 28).symm.trans h

/-- This interval of scalar cache assignments satisfies the original traversal rules. -/
theorem first_scalar_cache_span_0 :
    checkScalarCacheSpan false firstCachedScalarProfiles 0 412 = true := by
  have h64 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 32 32
    local_rule_0 local_rule_32
  have h96 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 64 32
    h64 local_rule_64
  have h128 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 96 32
    h96 local_rule_96
  have h160 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 128 32
    h128 local_rule_128
  have h192 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 160 32
    h160 local_rule_160
  have h224 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 192 32
    h192 local_rule_192
  have h256 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 224 32
    h224 local_rule_224
  have h288 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 256 32
    h256 local_rule_256
  have h320 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 288 32
    h288 local_rule_288
  have h352 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 320 32
    h320 local_rule_320
  have h384 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 352 32
    h352 local_rule_352
  have h412 := checkScalarCacheSpan_append false firstCachedScalarProfiles 0 384 28
    h384 local_rule_384
  exact h412

end Counting.RankExample.PathValuation
