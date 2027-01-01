module

public import SchubertCounting.Paper.CountingRankValuationFirstStart
public import SchubertCounting.Paper.CountingRankValuationFirstNext
public import SchubertCounting.Paper.CountingRankValuationNumericRanges
public import SchubertCounting.Paper.CountingRankValuationScalarCacheFirstCheck
public import SchubertCounting.Paper.CountingRankValuationScalarCacheFirstRange0

/-! # The checked valuation comparisons for the first rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

attribute [local irreducible] exampleUpdates exampleOutputs
attribute [local irreducible] firstCachedChoices firstCachedScalarProfiles

private theorem first_cached_valuation_tail :
    checkPathScalarSpanOfAllData false firstCachedScalarProfiles
      rankWalkCachedOutputs.toList firstCachedChoices 24 343 = true := by
  have h64 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 32 32
    first_cached_valuation_24 first_cached_valuation_56
  have h96 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 64 32
    h64 first_cached_valuation_88
  have h128 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 96 32
    h96 first_cached_valuation_120
  have h160 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 128 32
    h128 first_cached_valuation_152
  have h192 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 160 32
    h160 first_cached_valuation_184
  have h224 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 192 32
    h192 first_cached_valuation_216
  have h256 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 224 32
    h224 first_cached_valuation_248
  have h288 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 256 32
    h256 first_cached_valuation_280
  have h320 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 288 32
    h288 first_cached_valuation_312
  have h343 := checkPathScalarSpanOfAllData_append false firstCachedScalarProfiles
    rankWalkCachedOutputs.toList firstCachedChoices 24 320 23
    h320 first_cached_valuation_344
  exact h343

/-- All scaled order equations and all term comparisons hold for the first path. -/
theorem first_path_valuations : CheckedValuationPath false := by
  have hProfiles : pathScalarProfiles false = some firstCachedScalarProfiles :=
    firstCachedScalarProfiles_eq_of_span first_scalar_cache_span_0
  have hScalar : checkPathScalarSpan false 24 343 = true :=
    (checkPathScalarSpanOfAllData_eq hProfiles rankWalkCachedOutputs_eq
      firstCachedChoices_eq 24 343).symm.trans first_cached_valuation_tail
  exact checkedPathValuations_of_span false
    (checkPathValuationSpan_append false 0 24 343 first_valuation_start
      (checkPathValuationSpan_of_scalar false 24 343 hScalar))

end Counting.RankExample.PathValuation
