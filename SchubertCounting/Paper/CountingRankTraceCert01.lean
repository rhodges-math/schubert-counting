module

public import SchubertCounting.Paper.CountingRankTraceData

/-!
# A checked span of the rank-fourteen recurrence

The following kernel checks cover consecutive rows of the packed recurrence.
-/

@[expose] public section

namespace Counting.RankExample.Trace

private theorem span00 : CheckedSpan rankTrace rankTraceWords.2.2 1088 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span01 : CheckedSpan rankTrace rankTraceWords.2.2 1152 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span02 : CheckedSpan rankTrace rankTraceWords.2.2 1216 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span03 : CheckedSpan rankTrace rankTraceWords.2.2 1280 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span04 : CheckedSpan rankTrace rankTraceWords.2.2 1344 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span05 : CheckedSpan rankTrace rankTraceWords.2.2 1408 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span06 : CheckedSpan rankTrace rankTraceWords.2.2 1472 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span07 : CheckedSpan rankTrace rankTraceWords.2.2 1536 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span08 : CheckedSpan rankTrace rankTraceWords.2.2 1600 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span09 : CheckedSpan rankTrace rankTraceWords.2.2 1664 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span10 : CheckedSpan rankTrace rankTraceWords.2.2 1728 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span11 : CheckedSpan rankTrace rankTraceWords.2.2 1792 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span12 : CheckedSpan rankTrace rankTraceWords.2.2 1856 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span13 : CheckedSpan rankTrace rankTraceWords.2.2 1920 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span14 : CheckedSpan rankTrace rankTraceWords.2.2 1984 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span15 : CheckedSpan rankTrace rankTraceWords.2.2 2048 64 :=
  checkedSpan_of_scan (by decide +kernel)

/-- Every row in the indicated span passes the recurrence check. -/
theorem rankTraceCertified01 : CheckedSpan rankTrace rankTraceWords.2.2 1088 1024 :=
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
