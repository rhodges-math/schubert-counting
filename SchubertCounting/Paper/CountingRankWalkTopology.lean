module

public import SchubertCounting.Paper.CountingRankForest
public import SchubertCounting.Paper.CountingRankWalkEdges

/-! # The topology of the two rank-fourteen traversals -/

@[expose] public section

namespace Counting.RankExample

/-- A decoded row of a traversal uses an output root or an oriented retained equation. -/
inductive ExampleWalkStep where
  | root (output vertex : ℕ)
  | edge (equation : ℕ) (parent child : ExampleTerm)

/-- The original vertex visited at a traversal step. -/
def ExampleWalkStep.vertex : ExampleWalkStep → ℕ
  | .root _ vertex => vertex
  | .edge _ _ child => child.vertex

/-- The original supplying vertex, with a loop at a root. -/
def ExampleWalkStep.parentVertex : ExampleWalkStep → ℕ
  | .root _ vertex => vertex
  | .edge _ parent _ => parent.vertex

/-- An output number is present precisely at a root step. -/
def ExampleWalkStep.rootIndex : ExampleWalkStep → Option ℕ
  | .root output _ => some output
  | .edge _ _ _ => none

/-- Read one traversal code from the outputs and retained equations. -/
def decodeWalkStep (outputs : Array ℕ) (path : Array ExampleChoice) (code : ℕ) :
    Option ExampleWalkStep :=
  if code < 105 then outputs[code]?.map (ExampleWalkStep.root code)
  else
    let equation := (code - 105) / 2
    path[equation]?.map fun c =>
      if (code - 105) % 2 = 0 then .edge equation c.first c.second
      else .edge equation c.second c.first

/-- The retained equations in update order. -/
def walkChoices (second : Bool) : List ExampleChoice :=
  (decodeChoices exampleUpdates (pathDigits second)).getD []

/-- The propagated profiles in original vertex order. -/
def walkProfileTable (second : Bool) : Array (Option ExampleProfile) :=
  (pathProfiles second).getD #[]

/-- Traversal codes in chronological order. -/
def walkCodeAt (second : Bool) (i : ℕ) : ℕ :=
  ((pathWalk second)[i]?).getD 0

/-- Each of the two traversals proposes one row for each original vertex. -/
theorem pathWalk_length (second : Bool) : (pathWalk second).length = 412 := by
  cases second <;> decide +kernel

/-- The proposal to visit an original vertex at each traversal position. -/
def walkStepTable (second : Bool) : Array (Option ExampleWalkStep) :=
  (pathWalk second).toArray.map (decodeWalkStep exampleOutputs.toArray (walkChoices second).toArray)

/-- The candidate position of each original vertex, with an out-of-range sentinel. -/
def walkPositions (rows : Array (Option ExampleWalkStep)) : Array ℕ :=
  rows.toList.zipIdx.foldl (fun positions (step, i) =>
    match step with
    | none => positions
    | some step => positions.set! step.vertex i) (Array.replicate 412 412)

/-- Read a position from the candidate inverse. -/
def walkPositionAt (positions : Array ℕ) (vertex : ℕ) : ℕ :=
  positions[vertex]?.getD 412

/-- The profile recorded at an original vertex. -/
def walkProfileAt (profiles : Array (Option ExampleProfile)) (vertex : ℕ) : Option ExampleProfile :=
  profiles[vertex]?.join

/-- The output naming a profile's component, in original vertex coordinates. -/
def walkRootVertex (outputs : Array ℕ) (profile : ExampleProfile) : ℕ :=
  outputs[profile.root]?.getD 412

/-- The checks for one walk row and its parent and component. -/
def WalkRowValid (outputs : Array ℕ) (profiles : Array (Option ExampleProfile))
    (rows : Array (Option ExampleWalkStep)) (positions : Array ℕ)
    (i : ℕ) (row : ExampleWalkStep) (profile : ExampleProfile) : Prop :=
  let p := walkPositionAt positions row.parentVertex
  let rootV := walkRootVertex outputs profile
  let root := walkPositionAt positions rootV
  row.vertex < 412 ∧ walkPositionAt positions row.vertex = i ∧
    row.parentVertex < 412 ∧ p < 412 ∧ ((rows[p]?.join).map (·.vertex)) = some row.parentVertex ∧
    rootV < 412 ∧ root < 412 ∧ ((rows[root]?.join).map (·.vertex)) = some rootV ∧
    ((rows[root]?.join).bind (·.rootIndex)) = some profile.root ∧
    match row with
    | .root output _ => p = i ∧ root = i ∧ profile.root = output
    | .edge _ parent _ =>
      p < i ∧ ((walkProfileAt profiles parent.vertex).map (·.root)) = some profile.root

/-- Validity of a walk row is decidable. -/
instance (outputs : Array ℕ) (profiles : Array (Option ExampleProfile))
    (rows : Array (Option ExampleWalkStep)) (positions : Array ℕ)
    (i : ℕ) (row : ExampleWalkStep) (profile : ExampleProfile) :
    Decidable (WalkRowValid outputs profiles rows positions i row profile) := by
  cases row <;> unfold WalkRowValid <;> infer_instance

/-- Check the row itself and its profile, parent and component references. -/
def checkWalkRow (outputs : Array ℕ) (profiles : Array (Option ExampleProfile))
    (rows : Array (Option ExampleWalkStep)) (positions : Array ℕ) (i : ℕ) : Bool :=
  match rows[i]?.join with
  | none => false
  | some row =>
    match walkProfileAt profiles row.vertex with
    | none => false
    | some profile => decide (WalkRowValid outputs profiles rows positions i row profile)

/-- Check a contiguous span against the decoded rows and one shared inverse table. -/
def checkWalkTopologySpan (second : Bool) (start count : ℕ) : Bool :=
  let outputs := exampleOutputs.toArray
  let rows := walkStepTable second
  let positions := walkPositions rows
  let profiles := walkProfileTable second
  (List.range' start count).all (checkWalkRow outputs profiles rows positions)

/-- Topology checks of two consecutive spans of the walk combine to a check of their union. -/
theorem checkWalkTopologySpan_append (second : Bool) (start left right : ℕ)
    (h₁ : checkWalkTopologySpan second start left = true)
    (h₂ : checkWalkTopologySpan second (start + left) right = true) :
    checkWalkTopologySpan second start (left + right) = true := by
  unfold checkWalkTopologySpan at h₁ h₂ ⊢
  dsimp only at h₁ h₂ ⊢
  rw [← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨h₁, h₂⟩

/-- Soundness of the bounded check for a particular traversal row. -/
theorem walkRowValid_of_span (second : Bool) (start count i : ℕ)
    (hi : i ∈ List.range' start count) (h : checkWalkTopologySpan second start count = true) :
    let rows := walkStepTable second
    let profiles := walkProfileTable second
    ∃ row profile, rows[i]?.join = some row ∧ walkProfileAt profiles row.vertex = some profile ∧
      WalkRowValid exampleOutputs.toArray profiles rows (walkPositions rows) i row profile := by
  let rows := walkStepTable second
  let profiles := walkProfileTable second
  have hRow := List.all_eq_true.mp h i hi
  change checkWalkRow exampleOutputs.toArray profiles rows (walkPositions rows) i = true at hRow
  cases hr : rows[i]?.join with
  | none => simp [checkWalkRow, hr] at hRow
  | some row =>
    cases hp : walkProfileAt profiles row.vertex with
    | none => simp [checkWalkRow, hr, hp] at hRow
    | some profile =>
      exact ⟨row, profile, hr, hp,
        of_decide_eq_true (by simpa only [checkWalkRow, hr, hp] using hRow)⟩

end Counting.RankExample
