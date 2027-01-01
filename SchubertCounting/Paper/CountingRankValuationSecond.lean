module

public import SchubertCounting.Paper.CountingRankValuationSecondStart
public import SchubertCounting.Paper.CountingRankValuationSecondChoices24
public import SchubertCounting.Paper.CountingRankValuationSecondChoicesRemaining
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecondCheck

/-! # The checked valuation comparisons for the second rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- All scaled order equations and all term comparisons hold for the second path. -/
theorem second_path_valuations : CheckedValuationPath true := by
  have hProfiles : pathScalarProfiles true = some secondCachedScalarProfiles :=
    secondCachedScalarProfiles_eq
  have hLiteral : checkPathScalarSpanOfAllData true secondCachedScalarProfiles
      rankWalkCachedOutputs.toList secondCachedChoices 24 343 = true :=
    checkPathScalarSpanOfAllData_append true secondCachedScalarProfiles rankWalkCachedOutputs.toList
      secondCachedChoices 24 48 295 second_numeric_span_24 second_numeric_span_72
  have hScalar : checkPathScalarSpan true 24 343 = true :=
    (checkPathScalarSpanOfAllData_eq hProfiles rankWalkCachedOutputs_eq
      secondCachedChoices_eq 24 343).symm.trans hLiteral
  exact checkedPathValuations_of_span true
    (checkPathValuationSpan_append true 0 24 343 second_valuation_start
      (checkPathValuationSpan_of_scalar true 24 343 hScalar))

end Counting.RankExample.PathValuation
