module

public import SchubertCounting.Paper.CountingRankForest

/-! # Completeness turns certified local scalar cache equations into a register equality -/

@[expose] public section

namespace Counting.RankExample

attribute [local irreducible] pathProfiles exampleOutputs

/-- A full successful walk and the verified local cache equations certify the
entire projected register without evaluating that register a second time. -/
theorem pathProfilesWith_eq_of_cache {β : Type} (second : Bool) (root : ℕ → β)
    (step : Option ℕ → Option ℕ → β → β) (f : ExampleProfile → β)
    (hRoot : ∀ i, f ⟨i, []⟩ = root i)
    (hStep : ∀ plus minus p, f (p.extend plus minus) = step plus minus (f p))
    {cache : Array (Option β)} (hSize : cache.size = 412)
    (hChecks : PathCacheChecks second root step cache) (hWalk : walkChecks second = true) :
    pathProfilesWith second root step = some cache := by
  cases hp : pathProfiles second with
  | none =>
    unfold walkChecks at hWalk
    rw [hp] at hWalk
    cases hWalk
  | some profiles =>
    have hRun : pathProfilesWith second root step = some (profiles.map (Option.map f)) := by
      rw [pathProfilesWith_eq_map second root step f hRoot hStep, hp, Option.map_some]
    obtain ⟨hFit, hSize'⟩ := pathProfilesWith_cache_agrees second root step hChecks hRun
    rw [Array.size_map] at hSize'
    unfold walkChecks at hWalk
    rw [hp, Bool.and_eq_true, decide_eq_true_eq] at hWalk
    have hLen : profiles.toList.countP Option.isSome = profiles.toList.length := by
      rw [Array.length_toList, hSize']
      exact hWalk.1.1
    have hAll := List.countP_eq_length.1 hLen
    have hEq : profiles.map (Option.map f) = cache := by
      apply Array.ext
      · rw [Array.size_map, hSize', hSize]
      · intro i hi hCache
        have hi' : i < profiles.size := by simpa only [Array.size_map] using hi
        have hiList : i < profiles.toList.length := by simpa only [Array.length_toList] using hi'
        have hSome := hAll _ (List.getElem_mem (l := profiles.toList) hiList)
        rw [Array.getElem_toList] at hSome
        cases hv : profiles[i]'hi' with
        | none => simp [hv] at hSome
        | some p =>
          have hLive : ((profiles.map (Option.map f))[i]?).join = some (f p) := by
            rw [Array.getElem?_map, Array.getElem?_eq_getElem hi', hv, Option.map_some]
            rfl
          have hAt := hFit i (f p) hLive
          rw [Array.getElem?_eq_getElem hCache, Option.join_some] at hAt
          rw [Array.getElem_map, hv, Option.map_some, hAt]
    rw [hRun, hEq]

end Counting.RankExample
