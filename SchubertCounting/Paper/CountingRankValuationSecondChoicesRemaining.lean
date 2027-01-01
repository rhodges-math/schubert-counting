module

public import SchubertCounting.Paper.CountingRankValuationNumericRanges
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecond
public import SchubertCounting.Paper.CountingRankValuationChoiceCacheSecond
public import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Numeric comparisons 72 through 366 of the second rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

private theorem numeric_span_72 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 32 = true := by
  decide +kernel

private theorem numeric_span_104 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 104 32 = true := by
  decide +kernel

private theorem numeric_span_136 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 136 32 = true := by
  decide +kernel

private theorem numeric_span_168 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 168 32 = true := by
  decide +kernel

private theorem numeric_span_200 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 200 32 = true := by
  decide +kernel

private theorem numeric_span_232 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 232 32 = true := by
  decide +kernel

private theorem numeric_span_264 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 264 32 = true := by
  decide +kernel

private theorem numeric_span_296 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 296 32 = true := by
  decide +kernel

private theorem numeric_span_328 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 328 32 = true := by
  decide +kernel

private theorem numeric_span_360 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 360 7 = true := by
  decide +kernel

/-- All comparisons in the indicated range hold on the given scalar data. -/
theorem second_numeric_span_72 :
    checkPathScalarSpanOfAllData true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 295 = true := by
  have h136 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 64 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 32 32 numeric_span_72 numeric_span_104
  have h168 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 96 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 64 32 h136 numeric_span_136
  have h200 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 128 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 96 32 h168 numeric_span_168
  have h232 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 160 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 128 32 h200 numeric_span_200
  have h264 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 192 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 160 32 h232 numeric_span_232
  have h296 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 224 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 192 32 h264 numeric_span_264
  have h328 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 256 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 224 32 h296 numeric_span_296
  have h360 : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 72 288 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 72 256 32 h328 numeric_span_328
  exact checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles
    rankWalkCachedOutputs.toList
    secondCachedChoices 72 288 7 h360 numeric_span_360

end Counting.RankExample.PathValuation
