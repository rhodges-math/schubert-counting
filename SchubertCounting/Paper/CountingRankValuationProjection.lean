module

public import SchubertCounting.Paper.CountingRankForest

/-! # Scalar readings of the profiles propagated along the rank-fourteen paths -/

@[expose] public section

namespace Counting.RankExample

/-- A profile's scalar exponent reading and the information needed for its digit bounds. -/
structure ExampleProfileReading where
  /-- The output position of the root. -/
  root : ℕ
  /-- The packed integer reading of the exponent contribution. -/
  exponentRead : ℤ
  /-- The number of increments along the path to this vertex. -/
  incrementCount : ℕ
  /-- Every increment has coefficient one or negative one. -/
  unitSigns : Bool

/-- Read a letter when present, with zero for a constant term. -/
def readProfileLetter (parameters : Array ℤ) : Option ℕ → ℤ
  | none => 0
  | some i => parameters[i]?.getD 0

/-- Evaluate a profile using the packed parameter readings. -/
def readExampleProfile (parameters : Array ℤ) (profile : ExampleProfile) : ExampleProfileReading :=
  ⟨profile.root, (profile.increments.map fun (i, z) => z * (parameters[i]?.getD 0)).sum,
    profile.increments.length,
    profile.increments.all fun entry => decide (entry.2 = 1 ∨ entry.2 = -1)⟩

namespace ExampleProfileReading

/-- A root starts with zero exponent contribution and no increments. -/
def atRoot (root : ℕ) : ExampleProfileReading := ⟨root, 0, 0, true⟩

/-- Follow an oriented retained pair by adding and subtracting its two letter readings. -/
def extend (parameters : Array ℤ) (plus minus : Option ℕ)
    (profile : ExampleProfileReading) : ExampleProfileReading :=
  ⟨profile.root, readProfileLetter parameters plus - readProfileLetter parameters minus +
      profile.exponentRead,
    plus.toList.length + minus.toList.length + profile.incrementCount, profile.unitSigns⟩

/-- The profile bounds required by packed signed digit readback. -/
def accepted (profile : ExampleProfileReading) : Bool :=
  decide (profile.incrementCount ≤ 60) && profile.unitSigns

end ExampleProfileReading

/-- The profile at a root with no increments reads as the root reading. -/
theorem readExampleProfile_atRoot (parameters : Array ℤ) (root : ℕ) :
    readExampleProfile parameters ⟨root, []⟩ = ExampleProfileReading.atRoot root := rfl

/-- Reading a propagated profile commutes with the scalar update along the retained pair. -/
theorem readExampleProfile_extend (parameters : Array ℤ) (plus minus : Option ℕ)
    (profile : ExampleProfile) :
    readExampleProfile parameters
      ⟨profile.root, (plus.toList.map (fun i => (i, 1))) ++
        (minus.toList.map (fun i => (i, -1))) ++ profile.increments⟩ =
      (readExampleProfile parameters profile).extend parameters plus minus := by
  cases plus <;> cases minus <;>
    simp [readExampleProfile, ExampleProfileReading.extend, readProfileLetter] <;> omega

end Counting.RankExample
