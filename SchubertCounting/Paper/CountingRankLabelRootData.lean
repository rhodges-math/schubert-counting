module

public import SchubertCounting.Paper.CountingRankLabelAnchorAgreement
public import SchubertCounting.Paper.CountingRankLabels
public import SchubertCounting.Paper.CountingRankWalkRoots

/-! # The displayed Appendix anchors are those recovered by the walks -/

@[expose] public section

namespace Counting.RankExample

private theorem exampleCachedWalkRoots_eq (second : Bool) :
    compactWalkRoots (walkProfileTable second) = exampleCachedWalkRoots second := by
  cases second
  · exact firstWalkCachedRoots_eq
  · exact secondWalkCachedRoots_eq

/-- Both computational anchor maps meet the checked numerical anchor conditions. -/
theorem exampleAnchorConditions (second : Bool) : ExampleAnchorConditions second :=
  exampleAnchorConditions_of_cache second (exampleCachedWalkRoots_eq second)

/-- The displayed chart anchor map agrees with the propagated anchor map. -/
theorem exampleLabelAnchors_eq (second : Bool) :
    exampleLabelAnchors second = exampleAnchorMap second :=
  exampleLabelAnchors_eq_of_cache second (exampleCachedWalkRoots_eq second)

/-- At a final output, the concrete label's anchor is the root of its traversed component. -/
theorem exampleLabel_anchor_at (second : Bool) (i : Fin 105) :
    (exampleLabel second).anchor (examplePosition i) =
      examplePosition (exampleAnchorIndex second i) := by
  change exampleLabelAnchors second (examplePosition i) =
    examplePosition (exampleAnchorIndex second i)
  rw [exampleLabelAnchors_eq, exampleAnchorMap_position]

end Counting.RankExample
