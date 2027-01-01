module

public import SchubertCounting.Paper.CountingRankWalkRoots

/-! # Replay the first rank-fourteen walk on its certified compact data -/

@[expose] public section

namespace Counting.RankExample

/-- The compact rows are obtained from the walk steps. -/
theorem firstWalkCachedRows_eq :
    compactWalkRows (walkStepTable false) = firstWalkCachedRows := by
  rw [compactWalkRows_eq_pairs, rankWalkCachedOutputs_eq, firstWalkCachedPairs_eq]
  apply Array.toList_inj.mp
  apply eq_of_beq
  decide +kernel

/-- The inverse visits agree with their compact cache. -/
theorem firstWalkCachedPositions_eq :
    walkPositions (walkStepTable false) = firstWalkCachedPositions := by
  rw [walkPositions_eq_compact, firstWalkCachedRows_eq]
  apply Array.toList_inj.mp
  apply eq_of_beq
  decide +kernel

private theorem firstTopology0 : checkWalkTopologySpan false 0 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, firstWalkCachedRows_eq,
    firstWalkCachedRoots_eq, firstWalkCachedPositions_eq]
  decide +kernel

private theorem firstTopology103 : checkWalkTopologySpan false 103 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, firstWalkCachedRows_eq,
    firstWalkCachedRoots_eq, firstWalkCachedPositions_eq]
  decide +kernel

private theorem firstTopology206 : checkWalkTopologySpan false 206 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, firstWalkCachedRows_eq,
    firstWalkCachedRoots_eq, firstWalkCachedPositions_eq]
  decide +kernel

private theorem firstTopology309 : checkWalkTopologySpan false 309 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, firstWalkCachedRows_eq,
    firstWalkCachedRoots_eq, firstWalkCachedPositions_eq]
  decide +kernel

/-- Every proposed first-path row passes its parent and component checks. -/
theorem first_walk_topology : checkWalkTopologySpan false 0 412 = true :=
  checkWalkTopologySpan_append false 0 206 206
    (checkWalkTopologySpan_append false 0 103 103 firstTopology0 firstTopology103)
    (checkWalkTopologySpan_append false 206 103 103 firstTopology206 firstTopology309)

end Counting.RankExample
