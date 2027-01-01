module

public import SchubertCounting.Paper.CountingRankOutputProfiles
public import SchubertCounting.Paper.CountingRankValuations

/-! # The checked valuation equations at the appendix outputs -/

@[expose] public section

namespace Counting.RankExample

open PathValuation

attribute [local irreducible] pathProfiles exampleOutputs

/-- The order equation at a final output is the checked equation of its profile. -/
theorem exampleOutput_order {second : Bool} (h : CheckedValuationPath second) (i : Fin 105) :
    exponentValue second (exampleOutputProfile second i) =
      orderTarget second i.val (exampleOutputProfile second i) := by
  obtain ⟨profiles, _, hProfiles, _, hOrders, -⟩ := h
  let v := exampleOutputs[i.val]?.getD 0
  obtain ⟨p, hp, hOrder⟩ := hOrders v i.val (exampleOutput_mem_zipIdx i)
  have hRead := exampleOutputProfile_lookup second i
  rw [hProfiles, Option.getD_some] at hRead
  change profiles[v]?.join = some p at hp
  change profiles[v]?.join = some (exampleOutputProfile second i) at hRead
  rw [hp] at hRead
  exact (Option.some.inj hRead) ▸ hOrder

end Counting.RankExample
