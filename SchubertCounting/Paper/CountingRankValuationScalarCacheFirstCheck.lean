import SchubertCounting.Paper.CountingRankValuationScalarCacheFirst
import SchubertCounting.Paper.CountingRankValuationScalarCacheSound
import SchubertCounting.Paper.CountingRankFirstRows

/-! # Scalar profile cache verification for the first rank-fourteen path -/

namespace Counting.RankExample.PathValuation

/-- The locally checked scalar profile table is the computed first projected register. -/
theorem firstCachedScalarProfiles_eq_of_span
    (h : checkScalarCacheSpan false firstCachedScalarProfiles 0 412 = true) :
    pathProfilesWith false ExampleProfileReading.atRoot
      (ExampleProfileReading.extend (ValuationDigits.cachedParameterReadings false)) =
        some firstCachedScalarProfiles :=
  pathScalarProfileCache_eq_of_span false firstCachedScalarProfiles
    (by decide +kernel) h first_walk_valid

end Counting.RankExample.PathValuation
