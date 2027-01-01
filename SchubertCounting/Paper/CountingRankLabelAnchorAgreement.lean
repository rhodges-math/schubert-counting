module

public import SchubertCounting.Paper.CountingRankLabelAnchorTables
public import SchubertCounting.Paper.CountingRankOutputProfiles
public import SchubertCounting.Paper.CountingRankWalkCacheData

/-! # Compare the displayed label roots with the certified traversal cache -/

@[expose] public section

namespace Counting.RankExample

/-- The compact literal root register for the selected traversal. -/
def exampleCachedWalkRoots (second : Bool) : Array (Option ℕ) :=
  if second then secondWalkCachedRoots else firstWalkCachedRoots

private theorem cachedRoots_at_output (second : Bool) :
    ∀ i : Fin 105,
      (exampleCachedWalkRoots second)[rankWalkCachedOutputs[i.val]?.getD 0]?.join =
        some (exampleRootAt second i) := by
  cases second <;> decide +kernel

attribute [local irreducible] exampleOutputProfile exampleRootAt

/-- Reading the certified root at an output recovers the root in the displayed anchor list. -/
theorem exampleOutputRoot_agrees_of_cache (second : Bool)
    (hCache : compactWalkRoots (walkProfileTable second) = exampleCachedWalkRoots second)
    (i : Fin 105) :
    (exampleOutputProfile second i).root = exampleRootAt second i := by
  have h := cachedRoots_at_output second i
  have hv := congrArg (fun a : Array ℕ => a[i.val]?.getD 0) rankWalkCachedOutputs_eq
  rw [List.getElem?_toArray] at hv
  rw [← hv, ← hCache, compactWalkRoots_get] at h
  have hP := exampleOutputProfile_lookup second i
  change (((pathProfiles second).getD #[])[exampleOutputs[i.val]?.getD 0]?.join).map
    ExampleProfile.root = some (exampleRootAt second i) at h
  rw [hP, Option.map_some] at h
  exact Option.some.inj h

/-- The displayed and computed root maps give the same chart indices. -/
theorem exampleAnchorIndex_eq_table_of_cache (second : Bool)
    (hCache : compactWalkRoots (walkProfileTable second) = exampleCachedWalkRoots second) :
    exampleAnchorIndex second = exampleLabelAnchorIndex second := by
  funext i
  apply Fin.ext
  exact congrArg (fun r : ℕ => r % 105) (exampleOutputRoot_agrees_of_cache second hCache i)

/-- The finite anchor conditions for the displayed table therefore apply to the traversal. -/
theorem exampleAnchorConditions_of_cache (second : Bool)
    (hCache : compactWalkRoots (walkProfileTable second) = exampleCachedWalkRoots second) :
    ExampleAnchorConditions second := by
  have hI := exampleAnchorIndex_eq_table_of_cache second hCache
  have hR := exampleOutputRoot_agrees_of_cache second hCache
  unfold ExampleAnchorConditions
  simp only [hI, hR]
  exact exampleTableAnchorConditions second

/-- The root table and the propagated profiles give the same anchor map on all positions. -/
theorem exampleLabelAnchors_eq_of_cache (second : Bool)
    (hCache : compactWalkRoots (walkProfileTable second) = exampleCachedWalkRoots second) :
    exampleLabelAnchors second = exampleAnchorMap second := by
  funext e
  change examplePosition (exampleLabelAnchorIndex second (examplePosition.symm e)) =
    examplePosition (exampleAnchorIndex second (examplePosition.symm e))
  rw [exampleAnchorIndex_eq_table_of_cache second hCache]

end Counting.RankExample
