module

public import SchubertCounting.Paper.CountingRankValuationParamCacheFirst
public import SchubertCounting.Paper.CountingRankValuationParamCacheSecond

/-! # Certified parameter reading lookup for either rank-fourteen path -/

@[expose] public section

namespace Counting.RankExample.ValuationDigits

/-- The exact scalar readings indexed by the path and the parameter letter. -/
def cachedParameterReadings (second : Bool) : Array ℤ :=
  if second then secondCachedParameterReadings else firstCachedParameterReadings

/-- The lookup array agrees with the streamed readings of the original data. -/
theorem cachedParameterReadings_eq (second : Bool) :
    cachedParameterReadings second =
      Array.ofFn (fun i : Fin 60 =>
        readBaseEight 105
          (((if second then secondValuationWords else firstValuationWords)[i.val]?).getD 0)) := by
  cases second
  · exact firstCachedParameterReadings_eq
  · exact secondCachedParameterReadings_eq

/-- Fetch a verified reading, using zero for an out-of-range parameter index. -/
theorem cachedParameterReadings_getElem? (second : Bool) (i : ℕ) :
    (cachedParameterReadings second)[i]?.getD 0 =
      if i < 60 then
        readBaseEight 105
          (((if second then secondValuationWords else firstValuationWords)[i]?).getD 0)
      else 0 := by
  rw [cachedParameterReadings_eq]
  by_cases h : i < 60 <;> simp [h]

end Counting.RankExample.ValuationDigits
