module

public import SchubertCounting.Paper.CountingRankTraceData

/-!
# A checked span of the rank-fourteen recurrence

The following kernel checks cover consecutive rows of the packed recurrence.
-/

@[expose] public section

namespace Counting.RankExample.Trace

private theorem span00 : CheckedSpan rankTrace rankTraceWords.2.2 5184 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span01 : CheckedSpan rankTrace rankTraceWords.2.2 5248 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span02 : CheckedSpan rankTrace rankTraceWords.2.2 5312 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span03 : CheckedSpan rankTrace rankTraceWords.2.2 5376 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span04 : CheckedSpan rankTrace rankTraceWords.2.2 5440 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span05 : CheckedSpan rankTrace rankTraceWords.2.2 5504 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span06 : CheckedSpan rankTrace rankTraceWords.2.2 5568 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span07 : CheckedSpan rankTrace rankTraceWords.2.2 5632 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span08 : CheckedSpan rankTrace rankTraceWords.2.2 5696 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span09 : CheckedSpan rankTrace rankTraceWords.2.2 5760 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span10 : CheckedSpan rankTrace rankTraceWords.2.2 5824 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span11 : CheckedSpan rankTrace rankTraceWords.2.2 5888 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span12 : CheckedSpan rankTrace rankTraceWords.2.2 5952 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span13 : CheckedSpan rankTrace rankTraceWords.2.2 6016 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span14 : CheckedSpan rankTrace rankTraceWords.2.2 6080 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span15 : CheckedSpan rankTrace rankTraceWords.2.2 6144 64 :=
  checkedSpan_of_scan (by decide +kernel)

/-- Every row in the indicated span passes the recurrence check. -/
theorem rankTraceCertified05 : CheckedSpan rankTrace rankTraceWords.2.2 5184 1024 :=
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
