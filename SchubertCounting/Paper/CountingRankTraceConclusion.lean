module

public import SchubertCounting.Paper.CountingRankChart
public import SchubertCounting.Paper.CountingRankTraceEnds
public import SchubertCounting.Paper.CountingRankTraceCert00
public import SchubertCounting.Paper.CountingRankTraceCert01
public import SchubertCounting.Paper.CountingRankTraceCert02
public import SchubertCounting.Paper.CountingRankTraceCert03
public import SchubertCounting.Paper.CountingRankTraceCert04
public import SchubertCounting.Paper.CountingRankTraceCert05
public import SchubertCounting.Paper.CountingRankTraceCert06
public import SchubertCounting.Paper.CountingRankTraceCert07
public import SchubertCounting.Paper.CountingRankTraceCert08

/-!
# The rank-fourteen Schubert coefficient from Monk's rule

Together the checked spans certify every recurrence row. The last row
gives the coefficient for the displayed rank-fourteen permutations.
-/

@[expose] public section

namespace Counting.RankExample.Trace

private theorem rankTraceChecked : CheckedSpan rankTrace rankTraceWords.2.2 0 rankTraceLength :=
  CheckedSpan.append rankTraceFirst
    (CheckedSpan.append rankTraceCertified00
    (CheckedSpan.append rankTraceCertified01
    (CheckedSpan.append rankTraceCertified02
    (CheckedSpan.append rankTraceCertified03
    (CheckedSpan.append rankTraceCertified04
    (CheckedSpan.append rankTraceCertified05
    (CheckedSpan.append rankTraceCertified06
    (CheckedSpan.append rankTraceCertified07
    (CheckedSpan.append rankTraceCertified08
    rankTraceLast)))))))))

private theorem rankTraceOutput : permWord exampleW = rankTraceWords.2.2 := by
  decide +kernel

/-- The rank-fourteen example has Schubert structure constant three by Monk's rule. -/
theorem example_monk_count : coefficient exampleU exampleV exampleW = 3 := by
  have hs : RowSound rankTrace exampleW 8539 :=
    rowSound_of_span (by rw [rankTraceOutput]; exact rankTraceChecked)
      (show 8539 < rankTraceLength by decide)
  have hrow : permWord exampleU = (rankTrace.row 8539).left ∧
      permWord exampleV = (rankTrace.row 8539).right ∧ (rankTrace.row 8539).value = 3 := by
    decide +kernel
  exact (hs exampleU exampleV hrow.1 hrow.2.1).symm.trans hrow.2.2

end Counting.RankExample.Trace
