module

public import SchubertCounting.Paper.CountingRankTraceData

/-!
# A checked span of the rank-fourteen recurrence

The following kernel checks cover consecutive rows of the packed recurrence.
-/

@[expose] public section

namespace Counting.RankExample.Trace

private theorem span00 : CheckedSpan rankTrace rankTraceWords.2.2 4160 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span01 : CheckedSpan rankTrace rankTraceWords.2.2 4224 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span02 : CheckedSpan rankTrace rankTraceWords.2.2 4288 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span03 : CheckedSpan rankTrace rankTraceWords.2.2 4352 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span04 : CheckedSpan rankTrace rankTraceWords.2.2 4416 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span05 : CheckedSpan rankTrace rankTraceWords.2.2 4480 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span06 : CheckedSpan rankTrace rankTraceWords.2.2 4544 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span07 : CheckedSpan rankTrace rankTraceWords.2.2 4608 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span08 : CheckedSpan rankTrace rankTraceWords.2.2 4672 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span09 : CheckedSpan rankTrace rankTraceWords.2.2 4736 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span10 : CheckedSpan rankTrace rankTraceWords.2.2 4800 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span11 : CheckedSpan rankTrace rankTraceWords.2.2 4864 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span12 : CheckedSpan rankTrace rankTraceWords.2.2 4928 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span13 : CheckedSpan rankTrace rankTraceWords.2.2 4992 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span14 : CheckedSpan rankTrace rankTraceWords.2.2 5056 64 :=
  checkedSpan_of_scan (by decide +kernel)

private theorem span15 : CheckedSpan rankTrace rankTraceWords.2.2 5120 64 :=
  checkedSpan_of_scan (by decide +kernel)

/-- Every row in the indicated span passes the recurrence check. -/
theorem rankTraceCertified04 : CheckedSpan rankTrace rankTraceWords.2.2 4160 1024 :=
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
