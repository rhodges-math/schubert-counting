module

public import SchubertCounting.Paper.CountingRankValuationProjection

/-! # Shared scalar profile cache notation -/

@[expose] public section

namespace Counting.RankExample

deriving instance DecidableEq for ExampleProfileReading

namespace PathValuation

/-- Read one cached profile from a dictionary of scalar exponent readings. -/
def cachedProfileReading (dictionary : Array ℤ) (root count index : ℕ) :
    Option ExampleProfileReading :=
  some ⟨root, dictionary[index]?.getD 0, count, true⟩

end PathValuation
end Counting.RankExample
