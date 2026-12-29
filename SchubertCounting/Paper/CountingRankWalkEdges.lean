import SchubertCounting.Paper.CountingRankWalkData
import Mathlib.Data.List.Sort

/-!
# Roots and edges in the two rank-fourteen traversals

The low codes are the root outputs. The other codes specify each edge together
with a direction, and every edge number occurs exactly once in each traversal.
-/

namespace Counting.RankExample

/-- The list of root output positions in a traversal code. -/
def walkRoots (walk : List ℕ) : List ℕ := walk.filter fun i => decide (i < 105)

/-- Read edge numbers in a traversal code by removing the orientation bit. -/
def walkEdges (walk : List ℕ) : List ℕ :=
  walk.filterMap fun i => if 105 ≤ i then some ((i - 105) / 2) else none

/-- The two traversals each choose 45 roots and list every one of the 367 edges once. -/
theorem walk_edge_counts :
    (walkRoots firstWalk).length = 45 ∧ (walkRoots secondWalk).length = 45 ∧
      (walkEdges firstWalk).insertionSort (· ≤ ·) = List.range 367 ∧
      (walkEdges secondWalk).insertionSort (· ≤ ·) = List.range 367 := by
  decide +kernel

end Counting.RankExample
