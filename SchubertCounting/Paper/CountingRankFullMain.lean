module

public import SchubertCounting.Paper.CountingRankFiniteMain
public import SchubertCounting.Paper.CountingRankDigitSecond
public import SchubertCounting.Paper.CountingRankFullChange

/-!
# The weight-change bounds and the change of the optimum (unconditional)

With evaluation at generic matrices (`finiteValues_holds`, from the maximum normalized rank over
finite fields):
* `changeWeight_holds`: **the weight-change bounds** (the rational and the second weight bound).
-/

@[expose] public section

namespace Counting

/-- **The weight-change bounds.** -/
theorem changeWeight_holds : ChangeWeight :=
  CostChange.changeWeight_of_finiteValues finiteValues_holds

end Counting
