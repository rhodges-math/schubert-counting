module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecond
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSound
public import SchubertCounting.Paper.CountingRankSecondRows
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecondRange00
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecondRange24
public import SchubertCounting.Paper.CountingRankValuationScalarCacheSecondRemaining

/-! # Scalar profile cache verification for the second rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.PathValuation

/-- The locally checked scalar profile table is the computed second projected register. -/
theorem secondCachedScalarProfiles_eq_of_span
    (h : checkScalarCacheSpan true secondCachedScalarProfiles 0 412 = true) :
    pathProfilesWith true ExampleProfileReading.atRoot
      (ExampleProfileReading.extend (ValuationDigits.cachedParameterReadings true)) =
        some secondCachedScalarProfiles :=
  pathScalarProfileCache_eq_of_span true secondCachedScalarProfiles
    (by decide +kernel) h second_walk_valid

/-- All cached scalar profile readings for the second path are exact. -/
theorem secondCachedScalarProfiles_eq :
    pathProfilesWith true ExampleProfileReading.atRoot
      (ExampleProfileReading.extend (ValuationDigits.cachedParameterReadings true)) =
        some secondCachedScalarProfiles := by
  have h88 : checkScalarCacheSpan true secondCachedScalarProfiles 0 88 = true :=
    checkScalarCacheSpan_append true secondCachedScalarProfiles 0 24 64
      second_scalar_cache_span_0 second_scalar_cache_span_24
  exact secondCachedScalarProfiles_eq_of_span
    (checkScalarCacheSpan_append true secondCachedScalarProfiles 0 88 324
      h88 second_scalar_cache_span_88)

end Counting.RankExample.PathValuation
