module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheConditions
public import SchubertCounting.Paper.CountingRankWalkCacheSound

/-! # From verified local scalar assignments to the exact projected register -/

@[expose] public section

namespace Counting.RankExample.PathValuation

open ValuationDigits

attribute [local irreducible] exampleUpdates exampleOutputs pathDigits decodeChoices pathWalk

private theorem cachedScalarEdge_imp (parameters : Array ℤ)
    (cache : Array (Option ExampleProfileReading)) (terms : ExampleTerm × ExampleTerm) :
    (let (a, b) := terms
      ∃ p, cache[a.vertex]?.join = some p ∧
        cache[b.vertex]?.join = some (p.extend parameters a.letter b.letter)) →
    (let (a, b) := terms
      ∀ p, cache[a.vertex]?.join = some p →
        cache[b.vertex]?.join = some (p.extend parameters a.letter b.letter)) := by
  rcases terms with ⟨a, b⟩
  rintro ⟨p, hp, hChild⟩ q hq
  have he : q = p := Option.some.inj (hq.symm.trans hp)
  subst q
  exact hChild

/-- A scalar profile cache passing the span check over all `412` steps satisfies the path checks. -/
theorem scalarProfileCache_pathChecks
    (second : Bool) (cache : Array (Option ExampleProfileReading))
    (h : checkScalarCacheSpan second cache 0 412 = true) :
    PathCacheChecks second ExampleProfileReading.atRoot
      (ExampleProfileReading.extend (cachedParameterReadings second)) cache := by
  obtain ⟨path, hPath, hRules⟩ := cachedScalarCodeRules_of_span second cache h
  intro code hc
  have hr := hRules code hc
  rw [hPath, Option.getD_some]
  unfold WalkCacheRule
  unfold CachedScalarCodeRule at hr
  by_cases ht : code < 105
  · simp only [ite_eq_left ht] at hr ⊢
    obtain ⟨v, hv, hRoot⟩ := hr
    intro w hw
    have he : w = v := Option.some.inj (hw.symm.trans hv)
    subst w
    exact hRoot
  · simp only [ite_eq_right ht] at hr ⊢
    obtain ⟨choice, hChoice, hEdge⟩ := hr
    intro other hOther
    have he : other = choice := Option.some.inj (hOther.symm.trans hChoice)
    subst other
    let terms := if (code - 105) % 2 = 0 then (choice.first, choice.second)
      else (choice.second, choice.first)
    exact cachedScalarEdge_imp (cachedParameterReadings second) cache terms hEdge

/-- The verified local equations and the successful original walk determine the
entire projected scalar register. -/
theorem pathScalarProfileCache_eq_of_span
    (second : Bool) (cache : Array (Option ExampleProfileReading))
    (hSize : cache.size = 412) (h : checkScalarCacheSpan second cache 0 412 = true)
    (hWalk : walkChecks second = true) :
    pathProfilesWith second ExampleProfileReading.atRoot
      (ExampleProfileReading.extend (cachedParameterReadings second)) = some cache := by
  exact pathProfilesWith_eq_of_cache second ExampleProfileReading.atRoot _
    (readExampleProfile (cachedParameterReadings second))
    (readExampleProfile_atRoot (cachedParameterReadings second))
    (readExampleProfile_extend (cachedParameterReadings second))
    hSize (scalarProfileCache_pathChecks second cache h) hWalk

end Counting.RankExample.PathValuation
