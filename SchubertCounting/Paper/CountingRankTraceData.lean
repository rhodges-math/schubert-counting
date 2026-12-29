import SchubertCounting.Paper.CountingRankTraceCheck
import SchubertCounting.Paper.CountingRankTraceWords00
import SchubertCounting.Paper.CountingRankTraceWords01
import SchubertCounting.Paper.CountingRankTraceWords02
import SchubertCounting.Paper.CountingRankTraceRows00
import SchubertCounting.Paper.CountingRankTraceRows01
import SchubertCounting.Paper.CountingRankTraceRows02
import SchubertCounting.Paper.CountingRankTraceRows03
import SchubertCounting.Paper.CountingRankTraceRows04
import SchubertCounting.Paper.CountingRankTraceRows05
import SchubertCounting.Paper.CountingRankTraceRows06
import SchubertCounting.Paper.CountingRankTraceRows07
import SchubertCounting.Paper.CountingRankTraceRows08
import SchubertCounting.Paper.CountingRankTraceRows09
import SchubertCounting.Paper.CountingRankTraceRows10
import SchubertCounting.Paper.CountingRankTraceRows11

/-!
# The data of the rank-fourteen Monk recurrence

The permutation words and row records are split into subarrays for direct indexing.
-/

namespace Counting.RankExample.Trace

private def wordArrays : Array (Array (Array Nat)) :=
  #[rankTraceWords00, rankTraceWords01, rankTraceWords02]

private def rowArrays : Array (Array (Array Nat)) :=
  #[rankTraceRows00, rankTraceRows01, rankTraceRows02,
    rankTraceRows03, rankTraceRows04, rankTraceRows05,
    rankTraceRows06, rankTraceRows07, rankTraceRows08,
    rankTraceRows09, rankTraceRows10, rankTraceRows11]

private def readArrays (arrays : Array (Array (Array Nat))) (width i : Nat) : Nat :=
  let shard := (arrays[i / width]?).getD #[]
  let block := (shard[i % width / 64]?).getD #[]
  (block[i % 64]?).getD 0

/-- The packed rank-fourteen recurrence data. -/
def rankTrace : Table := ⟨readArrays wordArrays 1024, readArrays rowArrays 768⟩

/-- The number of rows in the rank-fourteen recurrence data. -/
def rankTraceLength : ℕ := 8540

/-- The indices of the first and second inputs and the output of the rank-fourteen example. -/
def rankTraceWords : ℕ × ℕ × ℕ := (24340626568713346, 62127241393631251, 24334600056316636)

end Counting.RankExample.Trace
