module

public import SchubertCounting.Paper.CountingRankValuationParamCache
public import SchubertCounting.Paper.CountingRankValuationMongeCache
public import SchubertCounting.Paper.CountingRankValuationData
public import SchubertCounting.Paper.CountingRankForest

/-!
# Scaled valuation rows of the rank-fourteen paths

The parameter rows are scaled by the positive determinant magnitude, and
the root row uses the prescribed column-by-column Monge digit order.
-/

@[expose] public section

namespace Counting.RankExample.PathValuation

open Counting.RankExample.ValuationDigits

/-- The 105 positions of the Monge digit rows in the rank-fourteen example. -/
abbrev Digit := Fin 105

/-- An integral row in the Monge digit order. -/
abbrev ValueRow := Digit → ℤ

/-- The common scale used to clear the denominators of the parameter rows. -/
def scale (second : Bool) : ℤ := if second then 1 else 2

/-- The Monge row of a lower triangular output position. -/
def mongeRow (i : Fin 105) (j : Digit) : ℤ :=
  match examplePositions[i.val]?, mongePositions[j.val]? with
  | some (r, c), some (u, v) => if c = v ∧ c ≤ u ∧ u ≤ r then 1 else 0
  | _, _ => 0

/-- The packed base-eight word of parameter row `i` of the chosen path, zero outside the range. -/
def parameterWord (second : Bool) (i : ℕ) : ℕ :=
  ((if second then secondValuationWords else firstValuationWords)[i]?).getD 0

/-- The scaled parameter row obtained from the base-eight data. -/
def parameterRow (second : Bool) (i : Fin 60) (j : Digit) : ℤ :=
  (((parameterWord second i.val / 8 ^ j.val % 8 : ℕ) : ℤ) - 3)

/-- View a finite array of rows at a natural number, returning zero outside its range. -/
def rowAt {m : ℕ} (v : Fin m → ValueRow) (i : ℕ) : ValueRow :=
  if h : i < m then v ⟨i, h⟩ else 0

private theorem mongeReading_eq (i : ℕ) :
    cachedMongeReadings[i]?.getD 0 = readValuation (rowAt mongeRow i) := by
  by_cases h : i < 105
  · rw [cachedMongeReadings_eq i h, rowAt, dite_eq_left h,
      readValuationLookup_eq examplePositions mongePositions mongePositions_length]
    apply congrArg readValuation
    funext j
    unfold mongeRow
    rcases examplePositions[i]? with _ | ⟨r, c⟩ <;>
      rcases mongePositions[j.val]? with _ | ⟨u, v⟩ <;> rfl
  · have hs : cachedMongeReadings.size ≤ i := cachedMongeReadings_size.symm ▸ Nat.le_of_not_gt h
    simp only [Array.getElem?_eq_none hs, Option.getD_none, rowAt, dite_eq_right h,
      Pi.zero_def, readValuation_zero]

private theorem parameterReading_eq (second : Bool) (i : ℕ) :
    (cachedParameterReadings second)[i]?.getD 0 =
      readValuation (rowAt (parameterRow second) i) := by
  rw [cachedParameterReadings_getElem?]
  by_cases h : i < 60
  · rw [ite_eq_left h, rowAt, dite_eq_left h, readBaseEight_eq]
    rfl
  · simp only [ite_eq_right h, rowAt, dite_eq_right h, Pi.zero_def, readValuation_zero]

private theorem mongeRow_bounds (i : Fin 105) (j : Digit) :
    0 ≤ mongeRow i j ∧ mongeRow i j ≤ 1 := by
  unfold mongeRow
  split <;> first | decide | split <;> decide

private theorem parameterRow_bounds (second : Bool) (i : Fin 60) (j : Digit) :
    -4 ≤ parameterRow second i j ∧ parameterRow second i j ≤ 4 := by
  let table := if second then secondValuationWords else firstValuationWords
  let v := table[i.val]?.getD 0 / 8 ^ j.val
  have h := Nat.mod_lt v (by decide : 0 < 8)
  change (-4 : ℤ) ≤ ((v % 8 : ℕ) : ℤ) - 3 ∧ ((v % 8 : ℕ) : ℤ) - 3 ≤ 4
  omega

private theorem mongeAt_bounds (i : ℕ) (j : Digit) :
    0 ≤ rowAt mongeRow i j ∧ rowAt mongeRow i j ≤ 1 := by
  by_cases hi : i < 105
  · simpa only [rowAt, dite_eq_left hi] using mongeRow_bounds ⟨i, hi⟩ j
  · simp only [rowAt, dite_eq_right hi, Pi.zero_apply]
    decide

private theorem parameterAt_bounds (second : Bool) (i : ℕ) (j : Digit) :
    -4 ≤ rowAt (parameterRow second) i j ∧ rowAt (parameterRow second) i j ≤ 4 := by
  by_cases hi : i < 60
  · simpa only [rowAt, dite_eq_left hi] using parameterRow_bounds second ⟨i, hi⟩ j
  · simp only [rowAt, dite_eq_right hi, Pi.zero_apply]
    decide

/-- A profile has at most sixty increments, all with unit absolute coefficient. -/
def BoundedProfile (profile : ExampleProfile) : Prop :=
  profile.increments.length ≤ 60 ∧ ∀ entry ∈ profile.increments, entry.2 = 1 ∨ entry.2 = -1

/-- The Boolean test for the bounds on the length and entries of a profile. -/
def profileCheck (profile : ExampleProfile) : Bool :=
  decide (profile.increments.length ≤ 60) &&
    profile.increments.all fun entry => decide (entry.2 = 1 ∨ entry.2 = -1)

/-- The profile test checks the bounds used in the digit readback. -/
theorem profileCheck_sound (profile : ExampleProfile) (h : profileCheck profile = true) :
    BoundedProfile profile := by
  simpa only [profileCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, BoundedProfile]
    using h

/-- The scaled valuation contribution of the propagated exponent increments. -/
def exponentValue (second : Bool) (profile : ExampleProfile) : ValueRow :=
  fun j => (profile.increments.map (fun e => e.2 * rowAt (parameterRow second) e.1 j)).sum

/-- The value of the letter multiplying an update variable, when present. -/
def letterValue (second : Bool) : Option ℕ → ValueRow
  | none => 0
  | some i => rowAt (parameterRow second) i

/-- The scaled valuation of an elementary update term. -/
def termValue (second : Bool) (profile : ExampleProfile) (term : ExampleTerm) : ValueRow :=
  fun j => scale second * rowAt mongeRow profile.root j +
    exponentValue second profile j + letterValue second term.letter j

/-- The scaled order equation at an output is the difference of its two Monge rows. -/
def orderTarget (second : Bool) (i : ℕ) (profile : ExampleProfile) : ValueRow :=
  fun j => scale second * (rowAt mongeRow i j - rowAt mongeRow profile.root j)

private theorem sumIncrements_bound (second : Bool) (xs : List (ℕ × ℤ))
    (hs : ∀ entry ∈ xs, entry.2 = 1 ∨ entry.2 = -1) (j : Digit) :
    let y := (xs.map (fun e => e.2 * rowAt (parameterRow second) e.1 j)).sum
    (-4 : ℤ) * xs.length ≤ y ∧ y ≤ (4 : ℤ) * xs.length := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    obtain ⟨hl, hu⟩ := parameterAt_bounds second e.1 j
    have hhead : -4 ≤ e.2 * rowAt (parameterRow second) e.1 j ∧
        e.2 * rowAt (parameterRow second) e.1 j ≤ 4 := by
      rcases hs e List.mem_cons_self with he | he
      · simpa only [he, one_mul] using And.intro hl hu
      · rw [he, neg_one_mul]
        omega
    change -(4 : ℤ) * (e :: es).length ≤ _ ∧ _ ≤ (4 : ℤ) * (e :: es).length
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem exponentValue_bounds (second : Bool) (p : ExampleProfile)
    (hp : BoundedProfile p) (j : Digit) :
    -240 ≤ exponentValue second p j ∧ exponentValue second p j ≤ 240 := by
  have hy := sumIncrements_bound second p.increments hp.2 j
  have hlen := hp.1
  change -(4 : ℤ) * p.increments.length ≤ exponentValue second p j ∧
    exponentValue second p j ≤ (4 : ℤ) * p.increments.length at hy
  omega

/-- Every propagated exponent value fits the signed digit range. -/
theorem exponentValue_digitBound (second : Bool) (p : ExampleProfile) (hp : BoundedProfile p) :
    ValuationBound (exponentValue second p) := by
  intro j
  have hd := exponentValue_bounds second p hp j
  omega

/-- The right side of each scaled order equation fits the signed digit range. -/
theorem orderTarget_digitBound (second : Bool) (i : ℕ) (p : ExampleProfile) :
    ValuationBound (orderTarget second i p) := by
  intro j
  have h₁ := mongeAt_bounds i j
  have h₂ := mongeAt_bounds p.root j
  cases second <;> simp [orderTarget, scale] <;> omega

/-- Every term cost used in the appendix fits the signed digit range. -/
theorem termValue_digitBound (second : Bool) (p : ExampleProfile) (t : ExampleTerm)
    (hp : BoundedProfile p) : ValuationBound (termValue second p t) := by
  intro j
  have hω := mongeAt_bounds p.root j
  have he := exponentValue_bounds second p hp j
  have hl : -4 ≤ letterValue second t.letter j ∧ letterValue second t.letter j ≤ 4 := by
    cases h : t.letter with
    | none => change (-4 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 4; decide
    | some i => exact parameterAt_bounds second i j
  cases second <;> simp [termValue, scale] <;> omega

/-- The scalar readings of the Monge rows of the outputs and of the parameter rows. -/
structure Readings where
  /-- The scalar readings of the Monge rows of the outputs. -/
  anchors : Array ℤ
  /-- The scalar readings of the parameter rows. -/
  parameters : Array ℤ

/-- The cached scalar readings of the chosen path. -/
def readings (second : Bool) : Readings :=
  ⟨cachedMongeReadings, cachedParameterReadings second⟩

/-- The scalar reading of the exponent of a profile: the signed sum of the readings of its
increments. -/
def exponentRead (r : Readings) (p : ExampleProfile) : ℤ :=
  (p.increments.map fun (i, z) => z * (r.parameters[i]?.getD 0)).sum

/-- The scalar reading of a letter, with zero for a constant term. -/
def letterRead (r : Readings) : Option ℕ → ℤ
  | none => 0
  | some i => r.parameters[i]?.getD 0

/-- The scalar reading of a term: the scaled Monge reading of the root plus the exponent reading
of the profile and the reading of the letter. -/
def termRead (second : Bool) (r : Readings) (p : ExampleProfile) (t : ExampleTerm) : ℤ :=
  scale second * (r.anchors[p.root]?.getD 0) + exponentRead r p + letterRead r t.letter

/-- The scalar reading of the order equation at output `i`: the scaled difference of the Monge
readings of `i` and of the root. -/
def orderRead (second : Bool) (r : Readings) (i : ℕ) (p : ExampleProfile) : ℤ :=
  scale second * (r.anchors[i]?.getD 0 - r.anchors[p.root]?.getD 0)

private theorem exponentRead_eq (second : Bool) (p : ExampleProfile) :
    exponentRead (readings second) p = readValuation (exponentValue second p) := by
  let f (e : ℕ × ℤ) : ValueRow := fun j => e.2 * rowAt (parameterRow second) e.1 j
  have he : exponentValue second p = fun j => ((p.increments.map f).map (· j)).sum := by
    funext j
    simp only [exponentValue, List.map_map, Function.comp_def, f]
  rw [he, readValuation_listSum, List.map_map, exponentRead]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rcases e with ⟨i, z⟩
  change z * (cachedParameterReadings second)[i]?.getD 0 = readValuation (f (i, z))
  rw [parameterReading_eq]
  exact (readValuation_mul z (rowAt (parameterRow second) i)).symm

private theorem termRead_eq (second : Bool) (p : ExampleProfile) (t : ExampleTerm) :
    termRead second (readings second) p t = readValuation (termValue second p t) := by
  have hl : letterRead (readings second) t.letter =
      readValuation (letterValue second t.letter) := by
    cases t.letter with
    | none => exact (readValuation_zero (d := 105)).symm
    | some i => exact parameterReading_eq second i
  rw [termRead, exponentRead_eq, hl]
  change scale second * (cachedMongeReadings)[p.root]?.getD 0 + _ + _ = _
  rw [mongeReading_eq, ← readValuation_mul, ← readValuation_add, ← readValuation_add]
  rfl

private theorem orderRead_eq (second : Bool) (i : ℕ) (p : ExampleProfile) :
    orderRead second (readings second) i p = readValuation (orderTarget second i p) := by
  change scale second * ((cachedMongeReadings)[i]?.getD 0 -
    (cachedMongeReadings)[p.root]?.getD 0) = _
  rw [mongeReading_eq, mongeReading_eq, ← readValuation_sub, ← readValuation_mul]
  rfl

/-- The profile recorded at the vertex `v`, if any. -/
def atProfile (profiles : Array (Option ExampleProfile)) (v : ℕ) : Option ExampleProfile :=
  profiles[v]?.join

/-- Check the order equation at the vertex `v` of output `i`: its profile passes `profileCheck`
and its exponent reading equals the order reading. -/
def checkOrder (second : Bool) (r : Readings) (profiles : Array (Option ExampleProfile))
    (v i : ℕ) : Bool :=
  match atProfile profiles v with
  | none => false
  | some p => profileCheck p && decide (exponentRead r p = orderRead second r i p)

/-- The scalar reading of a term whose vertex has a profile passing `profileCheck`. -/
def checkedTermRead (second : Bool) (r : Readings)
    (profiles : Array (Option ExampleProfile)) (term : ExampleTerm) : Option ℤ := do
  let p ← atProfile profiles term.vertex
  if profileCheck p then some (termRead second r p term) else none

/-- Check a choice on scalar readings: the two retained readings are equal, and the omitted
reading, when present, is strictly larger. -/
def checkChoice (second : Bool) (r : Readings) (profiles : Array (Option ExampleProfile))
    (choice : ExampleChoice) : Bool :=
  let value := checkedTermRead second r profiles
  match value choice.first, value choice.second with
  | some a, some b =>
    decide (a = b) && match choice.omitted with
      | none => true
      | some term => match value term with
        | none => false
        | some c => decide (a < c)
  | _, _ => false

/-- Check the full set of replayed valuation equations and comparisons. -/
def checkValuationData (second : Bool) (outputs : List ℕ)
    (profiles : Option (Array (Option ExampleProfile))) (choices : Option (List ExampleChoice)) :
    Bool :=
  match profiles, choices with
  | some profiles, some path =>
    let r := readings second
    outputs.zipIdx.all (fun (v, i) => checkOrder second r profiles v i) &&
      path.all (checkChoice second r profiles)
  | _, _ => false

/-- Check every scaled order equation and every retained and omitted term comparison. -/
def checkPathValuations (second : Bool) : Bool :=
  checkValuationData second exampleOutputs (pathProfiles second)
    (decodeChoices exampleUpdates (pathDigits second))


/-- Check a bounded span of the output valuations and update comparisons. -/
def checkPathValuationSpan (second : Bool) (start count : ℕ) : Bool :=
  match pathProfiles second, decodeChoices exampleUpdates (pathDigits second) with
  | some profiles, some path =>
    let r := readings second
    ((exampleOutputs.zipIdx.drop start).take count).all
        (fun (v, i) => checkOrder second r profiles v i) &&
      ((path.drop start).take count).all (checkChoice second r profiles)
  | _, _ => false

private theorem checkOrder_sound (second : Bool) (profiles : Array (Option ExampleProfile))
    (v i : ℕ) (h : checkOrder second (readings second) profiles v i = true) :
    ∃ p, atProfile profiles v = some p ∧ exponentValue second p = orderTarget second i p := by
  cases hp : atProfile profiles v with
  | none => simp [checkOrder, hp] at h
  | some p =>
    simp only [checkOrder, hp, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := profileCheck_sound p h.1
    refine ⟨p, rfl, eq_of_readValuation_eq (exponentValue_digitBound second p hb)
      (orderTarget_digitBound second i p) ?_⟩
    simpa only [exponentRead_eq, orderRead_eq] using h.2

private theorem checkedTermRead_sound (second : Bool)
    (profiles : Array (Option ExampleProfile)) (term : ExampleTerm) {a : ℤ}
    (h : checkedTermRead second (readings second) profiles term = some a) :
    ∃ p, atProfile profiles term.vertex = some p ∧ BoundedProfile p ∧
      readValuation (termValue second p term) = a := by
  cases hp : atProfile profiles term.vertex with
  | none => simp [checkedTermRead, hp] at h
  | some p =>
    by_cases hb : profileCheck p = true
    · refine ⟨p, rfl, profileCheck_sound p hb, ?_⟩
      simpa [checkedTermRead, hp, hb, termRead_eq] using h
    · simp [checkedTermRead, hp, hb] at h

/-- A checked choice has equal retained costs and a strictly higher omitted cost, when present. -/
def ChoiceComparisons (second : Bool) (profiles : Array (Option ExampleProfile))
    (choice : ExampleChoice) : Prop :=
  ∃ p q, atProfile profiles choice.first.vertex = some p ∧
    atProfile profiles choice.second.vertex = some q ∧
    termValue second p choice.first = termValue second q choice.second ∧
    ∀ term, choice.omitted = some term → ∃ v, atProfile profiles term.vertex = some v ∧
      toLex (termValue second p choice.first) < toLex (termValue second v term)

private theorem checkChoice_sound (second : Bool) (profiles : Array (Option ExampleProfile))
    (choice : ExampleChoice) (h : checkChoice second (readings second) profiles choice = true) :
    ChoiceComparisons second profiles choice := by
  cases hFirst : checkedTermRead second (readings second) profiles choice.first with
  | none => simp [checkChoice, hFirst] at h
  | some a =>
    cases hSecond : checkedTermRead second (readings second) profiles choice.second with
    | none => simp [checkChoice, hFirst, hSecond] at h
    | some b =>
      simp only [checkChoice, hFirst, hSecond, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, hp, hbp, hva⟩ := checkedTermRead_sound second profiles choice.first hFirst
      obtain ⟨q, hq, hbq, hvb⟩ := checkedTermRead_sound second profiles choice.second hSecond
      refine ⟨p, q, hp, hq, eq_of_readValuation_eq
        (termValue_digitBound second p choice.first hbp)
        (termValue_digitBound second q choice.second hbq) (hva.trans (h.1.trans hvb.symm)), ?_⟩
      intro term ht
      rw [ht] at h
      cases hRead : checkedTermRead second (readings second) profiles term with
      | none => simp [hRead] at h
      | some c =>
        obtain ⟨v, hv, hbv, hvc⟩ := checkedTermRead_sound second profiles term hRead
        have hlt : a < c := by simpa only [hRead, decide_eq_true_eq] using h.2
        refine ⟨v, hv, (readValuation_lt_iff (termValue_digitBound second p choice.first hbp)
          (termValue_digitBound second v term hbv)).mp ?_⟩
        rwa [hva, hvc]

/-- The replayed data exist, the profile at each output satisfies the order equation as a row, and
every choice satisfies `ChoiceComparisons`. -/
def CheckedValuationData (second : Bool) (outputs : List ℕ)
    (profileData : Option (Array (Option ExampleProfile)))
    (choiceData : Option (List ExampleChoice)) :
    Prop :=
  ∃ profiles choices, profileData = some profiles ∧ choiceData = some choices ∧
    (∀ v i, (v, i) ∈ outputs.zipIdx →
      ∃ p, atProfile profiles v = some p ∧ exponentValue second p = orderTarget second i p) ∧
    ∀ c ∈ choices, ChoiceComparisons second profiles c

private theorem checkedValuationData (second : Bool) (outputs : List ℕ)
    (profileData : Option (Array (Option ExampleProfile)))
    (choiceData : Option (List ExampleChoice))
    (h : checkValuationData second outputs profileData choiceData = true) :
    CheckedValuationData second outputs profileData choiceData := by
  cases profileData with
  | none => simp [checkValuationData] at h
  | some profiles =>
    cases choiceData with
    | none => simp [checkValuationData] at h
    | some choices =>
      simp only [checkValuationData, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨profiles, choices, rfl, rfl,
        fun v i hi => checkOrder_sound second profiles v i (h.1 (v, i) hi),
        fun c hc => checkChoice_sound second profiles c (h.2 c hc)⟩

/-- Every scaled order equation and every term comparison for a decoded path. -/
def CheckedValuationPath (second : Bool) : Prop :=
  CheckedValuationData second exampleOutputs (pathProfiles second)
    (decodeChoices exampleUpdates (pathDigits second))

/-- A successful check certifies the scaled order equations and all term comparisons. -/
theorem checkedPathValuations (second : Bool) (h : checkPathValuations second = true) :
    CheckedValuationPath second :=
  checkedValuationData second exampleOutputs _ _ h

end Counting.RankExample.PathValuation
