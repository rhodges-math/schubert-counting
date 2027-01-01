module

public import SchubertCounting.Paper.CountingRankTraceData

/-!
# A checked span of the rank-fourteen recurrence

The following kernel checks cover consecutive rows of the packed recurrence.
-/

@[expose] public section

namespace Counting.RankExample.Trace

private theorem span00 : CheckedSpan rankTrace rankTraceWords.2.2 6208 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span01 : CheckedSpan rankTrace rankTraceWords.2.2 6272 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span02 : CheckedSpan rankTrace rankTraceWords.2.2 6336 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span03 : CheckedSpan rankTrace rankTraceWords.2.2 6400 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span04 : CheckedSpan rankTrace rankTraceWords.2.2 6464 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span05 : CheckedSpan rankTrace rankTraceWords.2.2 6528 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span06 : CheckedSpan rankTrace rankTraceWords.2.2 6592 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span07 : CheckedSpan rankTrace rankTraceWords.2.2 6656 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span08 : CheckedSpan rankTrace rankTraceWords.2.2 6720 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span09 : CheckedSpan rankTrace rankTraceWords.2.2 6784 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span10 : CheckedSpan rankTrace rankTraceWords.2.2 6848 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span11 : CheckedSpan rankTrace rankTraceWords.2.2 6912 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span12 : CheckedSpan rankTrace rankTraceWords.2.2 6976 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span13 : CheckedSpan rankTrace rankTraceWords.2.2 7040 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span14 : CheckedSpan rankTrace rankTraceWords.2.2 7104 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span15 : CheckedSpan rankTrace rankTraceWords.2.2 7168 64 :=
  checkedSpan_of_scan (by decide +kernel)

/-- Every row in the indicated span passes the recurrence check. -/
theorem rankTraceCertified06 : CheckedSpan rankTrace rankTraceWords.2.2 6208 1024 :=
  CheckedSpan.append span00
    (CheckedSpan.append span01
    (CheckedSpan.append span02
    (CheckedSpan.append span03
    (CheckedSpan.append span04
    (CheckedSpan.append span05
    (CheckedSpan.append span06
    (CheckedSpan.append span07
    (CheckedSpan.append span08
    (CheckedSpan.append span09
    (CheckedSpan.append span10
    (CheckedSpan.append span11
    (CheckedSpan.append span12
    (CheckedSpan.append span13
    (CheckedSpan.append span14
    span15))))))))))))))

end Counting.RankExample.Trace
