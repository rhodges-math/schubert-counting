module

public import SchubertCounting.Paper.CountingRankWalkRootCache

/-! # The two checked tables of rank-fourteen component roots -/

@[expose] public section

namespace Counting.RankExample

/-- The first cache agrees with the propagated roots. -/
theorem firstWalkCachedRoots_eq :
    compactWalkRoots (walkProfileTable false) = firstWalkCachedRoots := by
  rw [compactWalkRoots_eq_pairs, rankWalkCachedOutputs_eq, firstWalkCachedPairs_eq]
  apply Array.toList_inj.mp
  apply eq_of_beq
  decide +kernel

/-- The second cache agrees with the propagated roots. -/
theorem secondWalkCachedRoots_eq :
    compactWalkRoots (walkProfileTable true) = secondWalkCachedRoots := by
  rw [compactWalkRoots_eq_pairs, rankWalkCachedOutputs_eq, secondWalkCachedPairs_eq]
  apply Array.toList_inj.mp
  apply eq_of_beq
  decide +kernel

end Counting.RankExample
