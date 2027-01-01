module

public import SchubertCounting.Paper.CountingRankValuations
public import SchubertCounting.Paper.CountingRankValuationProjection

/-! # Numerical valuation replay on compact scalar profiles -/

@[expose] public section

namespace Counting.RankExample.PathValuation

open ValuationDigits

attribute [local irreducible] exampleUpdates exampleOutputs pathDigits pathProfiles

/-- The compact scalar reading of each vertex along the selected path. -/
def pathScalarProfiles (second : Bool) : Option (Array (Option ExampleProfileReading)) :=
  pathProfilesWith second ExampleProfileReading.atRoot
    (ExampleProfileReading.extend (cachedParameterReadings second))

/-- The compact replay reads exactly the scalar data of the full profile register. -/
theorem pathScalarProfiles_eq (second : Bool) :
    pathScalarProfiles second =
      (pathProfiles second).map
        (Array.map (Option.map (readExampleProfile (cachedParameterReadings second)))) := by
  exact pathProfilesWith_eq_map second _ _ _
    (readExampleProfile_atRoot (cachedParameterReadings second))
    (readExampleProfile_extend (cachedParameterReadings second))

/-- Check the order equation at the vertex `v` of output `i`: its reading is accepted and its
exponent reading is the scaled difference of the Monge readings of `i` and of its root. -/
def checkProjectedOrder (second : Bool) (profiles : Array (Option ExampleProfileReading))
    (v i : ℕ) : Bool :=
  match profiles[v]?.join with
  | none => false
  | some p =>
    p.accepted && decide (p.exponentRead =
      scale second * (cachedMongeReadings[i]?.getD 0 - cachedMongeReadings[p.root]?.getD 0))

/-- The scalar reading of a term: the scaled Monge reading of the root of its vertex plus the
exponent reading and the letter reading, provided the vertex reading is accepted. -/
def projectedTerm (second : Bool) (profiles : Array (Option ExampleProfileReading))
    (term : ExampleTerm) : Option ℤ := do
  let p ← profiles[term.vertex]?.join
  if p.accepted then some (scale second * cachedMongeReadings[p.root]?.getD 0 + p.exponentRead +
    readProfileLetter (cachedParameterReadings second) term.letter) else none

/-- Check a choice for a valuation of terms: the two retained terms have equal values, and the
omitted term, when present, has a strictly larger value. -/
def checkTerms (value : ExampleTerm → Option ℤ) (choice : ExampleChoice) : Bool :=
  match value choice.first, value choice.second with
  | some a, some b =>
    decide (a = b) && match choice.omitted with
      | none => true
      | some term => match value term with
        | none => false
        | some c => decide (a < c)
  | _, _ => false

/-- Check an interval of scalar comparisons against given replay data. -/
def checkPathScalarSpanOfAllData (second : Bool)
    (profiles : Array (Option ExampleProfileReading)) (outputs : List ℕ)
    (path : List ExampleChoice) (start count : ℕ) : Bool :=
  ((outputs.zipIdx.drop start).take count).all
      (fun (v, i) => checkProjectedOrder second profiles v i) &&
    ((path.drop start).take count).all (checkTerms (projectedTerm second profiles))

/-- Check an interval using given scalar profile readings and the selected term pairs. -/
def checkPathScalarSpanOfData (second : Bool) (profiles : Array (Option ExampleProfileReading))
    (path : List ExampleChoice) (start count : ℕ) : Bool :=
  checkPathScalarSpanOfAllData second profiles exampleOutputs path start count

/-- Check an interval with a given scalar register and the term choices decoded from the path. -/
def checkPathScalarSpanWith (second : Bool) (profiles : Array (Option ExampleProfileReading))
    (start count : ℕ) : Bool :=
  match decodeChoices exampleUpdates (pathDigits second) with
  | some path => checkPathScalarSpanOfData second profiles path start count
  | none => false

/-- Check an interval of the appendix using only scalar profiles in the replay register. -/
def checkPathScalarSpan (second : Bool) (start count : ℕ) : Bool :=
  match pathScalarProfiles second with
  | some profiles => checkPathScalarSpanWith second profiles start count
  | none => false

/-- An exact scalar register can be given without recomputing its traversal. -/
theorem checkPathScalarSpanWith_eq {second : Bool} {profiles : Array (Option ExampleProfileReading)}
    (h : pathScalarProfiles second = some profiles) (start count : ℕ) :
    checkPathScalarSpanWith second profiles start count =
      checkPathScalarSpan second start count := by
  rw [checkPathScalarSpan, h]

/-- Exact serialized profiles and choices can both be passed directly to the checker. -/
theorem checkPathScalarSpanOfData_eq {second : Bool}
    {profiles : Array (Option ExampleProfileReading)}
    {path : List ExampleChoice} (h : pathScalarProfiles second = some profiles)
    (hPath : decodeChoices exampleUpdates (pathDigits second) = some path) (start count : ℕ) :
    checkPathScalarSpanOfData second profiles path start count =
      checkPathScalarSpan second start count := by
  rw [← checkPathScalarSpanWith_eq h start count, checkPathScalarSpanWith, hPath]

/-- The list of output registers may also be given by an exact cache. -/
theorem checkPathScalarSpanOfAllData_eq {second : Bool}
    {profiles : Array (Option ExampleProfileReading)} {outputs : Array ℕ}
    {path : List ExampleChoice} (h : pathScalarProfiles second = some profiles)
    (hOutputs : exampleOutputs.toArray = outputs)
    (hPath : decodeChoices exampleUpdates (pathDigits second) = some path) (start count : ℕ) :
    checkPathScalarSpanOfAllData second profiles outputs.toList path start count =
      checkPathScalarSpan second start count := by
  rw [← hOutputs, List.toList_toArray]
  exact checkPathScalarSpanOfData_eq h hPath start count

private theorem lookup_projected (second : Bool) (profiles : Array (Option ExampleProfile))
    (v : ℕ) :
    ((profiles.map (Option.map (readExampleProfile (cachedParameterReadings second))))[v]?).join =
      (profiles[v]?.join).map (readExampleProfile (cachedParameterReadings second)) := by
  rw [Array.getElem?_map]
  cases profiles[v]? <;> rfl

private theorem checkProjectedOrder_map (second : Bool) (profiles : Array (Option ExampleProfile))
    (v i : ℕ) :
    checkProjectedOrder second
        (profiles.map (Option.map (readExampleProfile (cachedParameterReadings second)))) v i =
      match profiles[v]?.join with
      | none => false
      | some p =>
        profileCheck p && decide (
          (readExampleProfile (cachedParameterReadings second) p).exponentRead =
            scale second *
              (cachedMongeReadings[i]?.getD 0 - cachedMongeReadings[p.root]?.getD 0)) := by
  unfold checkProjectedOrder
  rw [lookup_projected]
  cases profiles[v]?.join <;> rfl

private theorem projectedTerm_map (second : Bool) (profiles : Array (Option ExampleProfile))
    (term : ExampleTerm) :
    projectedTerm second
        (profiles.map (Option.map (readExampleProfile (cachedParameterReadings second)))) term =
      (profiles[term.vertex]?.join).bind fun p =>
        if profileCheck p then some (scale second * cachedMongeReadings[p.root]?.getD 0 +
          (readExampleProfile (cachedParameterReadings second) p).exponentRead +
            readProfileLetter (cachedParameterReadings second) term.letter) else none := by
  unfold projectedTerm
  rw [lookup_projected]
  cases profiles[term.vertex]?.join <;> rfl

/-- Projecting before the traversal gives the same decisions as reading every full profile. -/
theorem checkPathScalarSpan_eq (second : Bool) (start count : ℕ) :
    checkPathScalarSpan second start count = checkPathValuationSpan second start count := by
  unfold checkPathScalarSpan checkPathValuationSpan
  rw [pathScalarProfiles_eq]
  cases hp : pathProfiles second with
  | none => rfl
  | some profiles =>
    simp only [Option.map_some, checkPathScalarSpanWith]
    cases hc : decodeChoices exampleUpdates (pathDigits second) with
    | none => rfl
    | some path =>
      simp only [checkPathScalarSpanOfData, checkPathScalarSpanOfAllData, checkProjectedOrder_map]
      rw [funext (projectedTerm_map second profiles)]
      rfl

/-- Transfer a successful compact computation to the shared replay certificate. -/
theorem checkPathValuationSpan_of_scalar (second : Bool) (start count : ℕ)
    (h : checkPathScalarSpan second start count = true) :
    checkPathValuationSpan second start count = true :=
  (checkPathScalarSpan_eq second start count).symm.trans h

end Counting.RankExample.PathValuation
