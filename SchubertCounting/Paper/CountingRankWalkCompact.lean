module

public import Mathlib.Data.Bool.Basic
public import SchubertCounting.Paper.CountingRankWalkTopology

/-! # Compact data for checking the rank-fourteen traversal -/

@[expose] public section

namespace Counting.RankExample

/-- The original vertex, parent vertex and optional root output used by the topology checks. -/
abbrev WalkStepCoordinates := ℕ × ℕ × Option ℕ

/-- Forget the equation number and terms for the numerical topology check. -/
def ExampleWalkStep.coordinates (step : ExampleWalkStep) : WalkStepCoordinates :=
  (step.vertex, step.parentVertex, step.rootIndex)

/-- Retain the three fields required for checking each traversal row. -/
def compactWalkRows (rows : Array (Option ExampleWalkStep)) : Array (Option WalkStepCoordinates) :=
  rows.map (Option.map ExampleWalkStep.coordinates)

/-- The profile table restricted to the root field. -/
def compactWalkRoots (profiles : Array (Option ExampleProfile)) : Array (Option ℕ) :=
  profiles.map (Option.map ExampleProfile.root)

private theorem compactWalkRows_get (rows : Array (Option ExampleWalkStep)) (i : ℕ) :
    (compactWalkRows rows)[i]?.join = (rows[i]?.join).map ExampleWalkStep.coordinates := by
  rw [compactWalkRows, Array.getElem?_map]
  cases rows[i]? <;> rfl

/-- The root lookup is the root of the original profile at each visited vertex. -/
theorem compactWalkRoots_get (profiles : Array (Option ExampleProfile)) (i : ℕ) :
    (compactWalkRoots profiles)[i]?.join = (walkProfileAt profiles i).map ExampleProfile.root := by
  rw [compactWalkRoots, walkProfileAt, Array.getElem?_map]
  cases profiles[i]? <;> rfl

private theorem compactWalkRows_vertex (rows : Array (Option ExampleWalkStep)) (i : ℕ) :
    ((compactWalkRows rows)[i]?.join).map Prod.fst =
    (rows[i]?.join).map ExampleWalkStep.vertex := by
  rw [compactWalkRows_get]
  cases rows[i]?.join <;> rfl

private theorem compactWalkRows_root (rows : Array (Option ExampleWalkStep)) (i : ℕ) :
    ((compactWalkRows rows)[i]?.join).bind (·.2.2) =
    (rows[i]?.join).bind ExampleWalkStep.rootIndex := by
  rw [compactWalkRows_get]
  cases rows[i]?.join <;> rfl

/-- The coordinate comparisons of one row of the replay. -/
def CompactWalkRowValid (outputs : Array ℕ) (profileRoots : Array (Option ℕ))
    (rows : Array (Option WalkStepCoordinates)) (positions : Array ℕ)
    (i : ℕ) (row : WalkStepCoordinates) (profileRoot : ℕ) : Prop :=
  let p := walkPositionAt positions row.2.1
  let rootV := outputs[profileRoot]?.getD 412
  let root := walkPositionAt positions rootV
  row.1 < 412 ∧ walkPositionAt positions row.1 = i ∧
    row.2.1 < 412 ∧ p < 412 ∧ ((rows[p]?.join).map Prod.fst) = some row.2.1 ∧
    rootV < 412 ∧ root < 412 ∧ ((rows[root]?.join).map Prod.fst) = some rootV ∧
    ((rows[root]?.join).bind (·.2.2)) = some profileRoot ∧
    match row.2.2 with
    | some output => p = i ∧ root = i ∧ profileRoot = output
    | none => p < i ∧ profileRoots[row.2.1]?.join = some profileRoot

/-- Validity of a compact walk row is decidable. -/
instance (outputs : Array ℕ) (profileRoots : Array (Option ℕ))
    (rows : Array (Option WalkStepCoordinates)) (positions : Array ℕ)
    (i : ℕ) (row : WalkStepCoordinates) (profileRoot : ℕ) :
    Decidable (CompactWalkRowValid outputs profileRoots rows positions i row profileRoot) := by
  unfold CompactWalkRowValid
  cases row.2.2 <;> infer_instance

private theorem compactWalkRowValid_iff (outputs : Array ℕ)
    (profiles : Array (Option ExampleProfile))
    (rows : Array (Option ExampleWalkStep)) (positions : Array ℕ)
    (i : ℕ) (row : ExampleWalkStep) (profile : ExampleProfile) :
    CompactWalkRowValid outputs (compactWalkRoots profiles) (compactWalkRows rows)
      positions i row.coordinates profile.root ↔
        WalkRowValid outputs profiles rows positions i row profile := by
  unfold CompactWalkRowValid WalkRowValid
  dsimp only [ExampleWalkStep.coordinates, walkRootVertex]
  simp only [compactWalkRows_vertex, compactWalkRows_root]
  cases row with
  | root output vertex => rfl
  | edge equation parent child =>
    rw [compactWalkRoots_get]
    rfl

/-- The inverse visits can also be tabulated directly from the compact rows. -/
def compactWalkPositions (rows : Array (Option WalkStepCoordinates)) : Array ℕ :=
  rows.toList.zipIdx.foldl (fun positions (step, i) =>
    match step with
    | none => positions
    | some step => positions.set! step.1 i) (Array.replicate 412 412)

/-- Tabulating inverse visits commutes with forgetting the terms of each row. -/
theorem walkPositions_eq_compact (rows : Array (Option ExampleWalkStep)) :
    walkPositions rows = compactWalkPositions (compactWalkRows rows) := by
  unfold walkPositions compactWalkPositions compactWalkRows
  rw [Array.toList_map, List.zipIdx_map, List.foldl_map]
  congr 1
  funext positions entry
  rcases entry with ⟨row, i⟩
  cases row <;> rfl

/-- Check one visit using the compact coordinates and roots. -/
def checkCompactWalkRow (outputs : Array ℕ) (profileRoots : Array (Option ℕ))
    (rows : Array (Option WalkStepCoordinates)) (positions : Array ℕ) (i : ℕ) : Bool :=
  match rows[i]?.join with
  | none => false
  | some row =>
    match profileRoots[row.1]?.join with
    | none => false
    | some root => decide (CompactWalkRowValid outputs profileRoots rows positions i row root)

private theorem checkCompactWalkRow_eq (outputs : Array ℕ)
    (profiles : Array (Option ExampleProfile))
    (rows : Array (Option ExampleWalkStep)) (positions : Array ℕ) (i : ℕ) :
    checkCompactWalkRow outputs (compactWalkRoots profiles) (compactWalkRows rows) positions i =
      checkWalkRow outputs profiles rows positions i := by
  unfold checkCompactWalkRow checkWalkRow
  rw [compactWalkRows_get]
  cases h : rows[i]?.join with
  | none => rfl
  | some row =>
    simp only [Option.map_some, ExampleWalkStep.coordinates, compactWalkRoots_get]
    cases hp : walkProfileAt profiles row.vertex with
    | none => rfl
    | some profile =>
      exact Bool.decide_congr
        (compactWalkRowValid_iff outputs profiles rows positions i row profile)

/-- A bounded compact check reuses all the small lookup tables. -/
def checkCompactWalkSpan (outputs : Array ℕ) (profileRoots : Array (Option ℕ))
    (rows : Array (Option WalkStepCoordinates)) (positions : Array ℕ) (start count : ℕ) : Bool :=
  (List.range' start count).all (checkCompactWalkRow outputs profileRoots rows positions)

/-- Checking the compact data certifies the same rows of the walk. -/
theorem checkWalkTopologySpan_eq_compact (second : Bool) (start count : ℕ) :
    checkWalkTopologySpan second start count =
      checkCompactWalkSpan exampleOutputs.toArray (compactWalkRoots (walkProfileTable second))
        (compactWalkRows (walkStepTable second))
          (walkPositions (walkStepTable second)) start count := by
  unfold checkWalkTopologySpan checkCompactWalkSpan
  apply List.all_congr rfl
  intro i
  exact (checkCompactWalkRow_eq _ _ _ _ i).symm

end Counting.RankExample
