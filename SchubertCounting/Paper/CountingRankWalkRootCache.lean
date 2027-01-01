module

public import SchubertCounting.Paper.CountingRankWalkPairCache

/-! # The root-only replay of the rank-fourteen walks -/

@[expose] public section

namespace Counting.RankExample

/-- Replay only the root number at every vertex. -/
def walkRootOnly (second : Bool) : Array (Option ℕ) :=
  (pathProfilesWith second id (fun _ _ root => root)).getD #[]

/-- The small replay gives the root projection of the full profile table. -/
theorem compactWalkRoots_eq_replay (second : Bool) :
    compactWalkRoots (walkProfileTable second) = walkRootOnly second := by
  rw [walkRootOnly, pathProfilesWith_eq_map second id (fun _ _ root => root) ExampleProfile.root
    (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold compactWalkRoots walkProfileTable
  cases pathProfiles second with
  | none => exact Array.map_empty
  | some profiles => rfl

/-- The same root replay can use the certified vertex pairs as its entire edge input. -/
theorem compactWalkRoots_eq_pairs (second : Bool) :
    compactWalkRoots (walkProfileTable second) =
      (walkRootsWithPairs exampleOutputs.toArray (walkChoiceVertices (walkChoices second))
        (pathWalk second)).getD #[] := by
  rw [compactWalkRoots_eq_replay]
  unfold walkRootOnly
  cases hd : decodeChoices exampleUpdates (pathDigits second) with
  | none =>
    have hm : pathDigits second ∈ [exampleDigits, secondDigits] := by
      cases second <;> simp [pathDigits]
    have h := List.all_eq_true.mp example_path_counts _ hm
    simp [hd] at h
  | some path =>
    rw [pathProfilesWith_roots_eq_pairs second path hd]
    simp only [walkChoices, hd, Option.getD_some, walkChoiceVertices]

end Counting.RankExample
