module

public import SchubertCounting.Paper.CountingRankWalkRoots

/-! # Replay the second rank-fourteen walk on its certified compact data -/

@[expose] public section

namespace Counting.RankExample

/-- The compact rows are obtained from the walk steps. -/
theorem secondWalkCachedRows_eq :
    compactWalkRows (walkStepTable true) = secondWalkCachedRows := by
  rw [compactWalkRows_eq_pairs, rankWalkCachedOutputs_eq, secondWalkCachedPairs_eq]
  apply Array.toList_inj.mp
  apply eq_of_beq
  decide +kernel

/-- The inverse visits agree with their compact cache. -/
theorem secondWalkCachedPositions_eq :
    walkPositions (walkStepTable true) = secondWalkCachedPositions := by
  rw [walkPositions_eq_compact, secondWalkCachedRows_eq]
  apply Array.toList_inj.mp
  apply eq_of_beq
  decide +kernel

private theorem secondTopology0 : checkWalkTopologySpan true 0 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, secondWalkCachedRows_eq,
    secondWalkCachedRoots_eq, secondWalkCachedPositions_eq]
  decide +kernel

private theorem secondTopology103 : checkWalkTopologySpan true 103 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, secondWalkCachedRows_eq,
    secondWalkCachedRoots_eq, secondWalkCachedPositions_eq]
  decide +kernel

private theorem secondTopology206 : checkWalkTopologySpan true 206 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, secondWalkCachedRows_eq,
    secondWalkCachedRoots_eq, secondWalkCachedPositions_eq]
  decide +kernel

private theorem secondTopology309 : checkWalkTopologySpan true 309 103 = true := by
  rw [checkWalkTopologySpan_eq_compact, rankWalkCachedOutputs_eq, secondWalkCachedRows_eq,
    secondWalkCachedRoots_eq, secondWalkCachedPositions_eq]
  decide +kernel

/-- Every proposed second-path row passes its parent and component checks. -/
theorem second_walk_topology : checkWalkTopologySpan true 0 412 = true :=
  checkWalkTopologySpan_append true 0 206 206
    (checkWalkTopologySpan_append true 0 103 103 secondTopology0 secondTopology103)
    (checkWalkTopologySpan_append true 206 103 103 secondTopology206 secondTopology309)

end Counting.RankExample
