module

public import SchubertCounting.Paper.CountingRankValuationScalarCacheCore
public import SchubertCounting.Paper.CountingRankValuationParamCache

/-! # Verification of the local equations in a scalar profile cache -/

@[expose] public section

namespace Counting.RankExample.PathValuation

open ValuationDigits

/-- The two retained terms of a pair, in the direction given by the parity of the traversal code. -/
def directedTerms (code : ℕ) (pair : ExampleChoice) : ExampleTerm × ExampleTerm :=
  if (code - 105) % 2 = 0 then (pair.first, pair.second) else (pair.second, pair.first)

/-- The root assignment or directed retained-edge equation for one traversal code. -/
def CachedScalarCodeRule (parameters : Array ℤ) (outputs : Array ℕ) (choices : Array ExampleChoice)
    (cache : Array (Option ExampleProfileReading)) (code : ℕ) : Prop :=
  if code < 105 then
    ∃ vertex, outputs[code]? = some vertex ∧
      cache[vertex]?.join = some (ExampleProfileReading.atRoot code)
  else
    ∃ pair, choices[(code - 105) / 2]? = some pair ∧
      let (a, b) := directedTerms code pair
      ∃ parent, cache[a.vertex]?.join = some parent ∧
        cache[b.vertex]?.join = some (parent.extend parameters a.letter b.letter)

/-- The Boolean test for `CachedScalarCodeRule`. -/
def checkCachedScalarCode (parameters : Array ℤ) (outputs : Array ℕ)
    (choices : Array ExampleChoice) (cache : Array (Option ExampleProfileReading))
    (code : ℕ) : Bool :=
  if code < 105 then
    match outputs[code]? with
    | none => false
    | some vertex => decide (cache[vertex]?.join = some (ExampleProfileReading.atRoot code))
  else
    match choices[(code - 105) / 2]? with
    | none => false
    | some pair =>
      let (a, b) := directedTerms code pair
      match cache[a.vertex]?.join with
      | none => false
      | some parent =>
        decide (cache[b.vertex]?.join = some (parent.extend parameters a.letter b.letter))

private theorem cachedScalarCodeRule_of_check {parameters : Array ℤ} {outputs : Array ℕ}
    {choices : Array ExampleChoice} {cache : Array (Option ExampleProfileReading)} {code : ℕ}
    (h : checkCachedScalarCode parameters outputs choices cache code = true) :
    CachedScalarCodeRule parameters outputs choices cache code := by
  unfold checkCachedScalarCode at h
  unfold CachedScalarCodeRule
  by_cases hc : code < 105
  · rw [ite_eq_left hc] at h ⊢
    cases hv : outputs[code]? with
    | none => simp [hv] at h
    | some v => exact ⟨v, rfl, by simpa only [hv, decide_eq_true_eq] using h⟩
  · rw [ite_eq_right hc] at h ⊢
    cases he : choices[(code - 105) / 2]? with
    | none => simp [he] at h
    | some pair =>
      cases hab : directedTerms code pair with
      | mk a b =>
        simp only [he, hab] at h
        refine ⟨pair, rfl, ?_⟩
        simp only [hab]
        cases ha : cache[a.vertex]?.join with
        | none => simp [ha] at h
        | some p => exact ⟨p, rfl, by simpa only [ha, decide_eq_true_eq] using h⟩

/-- Read a range of local cache equations using the given output and choice data. -/
def checkScalarCacheSpanOfData (second : Bool) (cache : Array (Option ExampleProfileReading))
    (outputs : Array ℕ) (path : List ExampleChoice) (start count : ℕ) : Bool :=
  ((pathWalk second).drop start |>.take count).all
    (checkCachedScalarCode (cachedParameterReadings second) outputs path.toArray cache)

/-- Read a range of local cache equations in traversal order. -/
def checkScalarCacheSpan (second : Bool) (cache : Array (Option ExampleProfileReading))
    (start count : ℕ) : Bool :=
  match decodeChoices exampleUpdates (pathDigits second) with
  | none => false
  | some path => checkScalarCacheSpanOfData second cache exampleOutputs.toArray path start count

section

attribute [local irreducible] exampleUpdates exampleOutputs pathDigits decodeChoices

/-- Verified output and term tables can be passed directly to the local checker. -/
theorem checkScalarCacheSpanOfData_eq {second : Bool} {outputs : Array ℕ}
    {path : List ExampleChoice}
    (hOutputs : exampleOutputs.toArray = outputs)
    (hPath : decodeChoices exampleUpdates (pathDigits second) = some path)
    (cache : Array (Option ExampleProfileReading)) (start count : ℕ) :
    checkScalarCacheSpanOfData second cache outputs path start count =
      checkScalarCacheSpan second cache start count := by
  have hChoices :
      checkScalarCacheSpan second cache start count =
        checkScalarCacheSpanOfData second cache exampleOutputs.toArray path start count :=
    congrArg (fun decoded : Option (List ExampleChoice) =>
      match decoded with
      | none => false
      | some chosen =>
          checkScalarCacheSpanOfData second cache exampleOutputs.toArray chosen start count) hPath
  have hRegisters :=
    congrArg (fun out => checkScalarCacheSpanOfData second cache out path start count) hOutputs
  exact (hChoices.trans hRegisters).symm

end

/-- Consecutive checked ranges combine into the whole checked range. -/
theorem checkScalarCacheSpan_append (second : Bool) (cache : Array (Option ExampleProfileReading))
    (start left right : ℕ)
    (hL : checkScalarCacheSpan second cache start left = true)
    (hR : checkScalarCacheSpan second cache (start + left) right = true) :
    checkScalarCacheSpan second cache start (left + right) = true := by
  unfold checkScalarCacheSpan checkScalarCacheSpanOfData at hL hR ⊢
  cases hp : decodeChoices exampleUpdates (pathDigits second) with
  | none => simp [hp] at hL
  | some path =>
    simp only [hp] at hL hR
    simp only [List.take_add, List.all_append, List.drop_drop, Bool.and_eq_true]
    exact ⟨hL, hR⟩

private theorem scalarCacheWalk_length (second : Bool) : (pathWalk second).length = 412 := by
  cases second <;> decide +kernel

/-- A successful full traversal check verifies all of its local scalar equations. -/
theorem cachedScalarCodeRules_of_span (second : Bool) (cache : Array (Option ExampleProfileReading))
    (h : checkScalarCacheSpan second cache 0 412 = true) :
    ∃ path, decodeChoices exampleUpdates (pathDigits second) = some path ∧
      ∀ code ∈ pathWalk second,
        CachedScalarCodeRule (cachedParameterReadings second) exampleOutputs.toArray path.toArray
          cache code := by
  unfold checkScalarCacheSpan checkScalarCacheSpanOfData at h
  cases hp : decodeChoices exampleUpdates (pathDigits second) with
  | none => simp [hp] at h
  | some path =>
    simp only [hp, List.drop_zero, List.take_of_length_le (scalarCacheWalk_length second).le] at h
    exact ⟨path, rfl, fun code hc => cachedScalarCodeRule_of_check (List.all_eq_true.mp h code hc)⟩

end Counting.RankExample.PathValuation
