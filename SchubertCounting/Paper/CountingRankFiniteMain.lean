module

public import SchubertCounting.Paper.CountingRankFinite
public import SchubertCounting.Paper.CountingRankSecondMain

/-!
# Evaluation at generic matrices (unconditional)

`Counting.finiteValues_holds`: evaluation at generic matrices, from the maximum normalized rank over
finite fields (`secondRank_holds`) through the common domain and its extension to parameter fields.
-/

@[expose] public section

namespace Counting

/-- **Evaluation at generic matrices.** -/
theorem finiteValues_holds : FiniteValues :=
  finiteValues_of_secondRank secondRank_holds

end Counting
