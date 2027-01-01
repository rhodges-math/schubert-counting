module

public import SchubertCounting.Paper.CountingRankLabelCodes

/-! # The two numbered Appendix anchor tables -/

@[expose] public section

namespace Counting.RankExample

/-- The output root numbers of the first decoded path, in lower position order. -/
def firstRoots : List ℕ :=
  [0, 0, 2, 0, 2, 5, 0, 2, 8, 9, 0, 2, 8, 13, 13, 0, 2, 8, 18, 19, 19, 21,
   21, 21, 21, 21, 21, 21, 28, 28, 28, 28, 28, 28, 28, 28, 36, 36, 36, 36, 36, 36, 36, 36,
   36, 45, 46, 47, 48, 2, 50, 50, 50, 50, 50, 55, 56, 57, 8, 8, 60, 8, 62, 62, 62, 62,
   66, 67, 68, 69, 70, 71, 72, 73, 2, 75, 48, 77, 78, 79, 80, 81, 9, 83, 84, 85, 8, 8,
   88, 88, 88, 91, 92, 93, 19, 18, 96, 18, 98, 99, 99, 99, 99, 99, 99]

/-- The output root numbers of the second decoded path, in lower position order. -/
def secondRoots : List ℕ :=
  [0, 0, 2, 0, 2, 5, 0, 2, 2, 9, 0, 11, 2, 13, 13, 0, 11, 17, 17, 19, 19, 21,
   21, 21, 21, 21, 21, 21, 28, 28, 28, 28, 28, 28, 28, 28, 36, 36, 36, 36, 36, 36, 36, 36,
   36, 45, 46, 47, 48, 11, 50, 50, 50, 50, 50, 55, 56, 57, 2, 2, 60, 17, 62, 62, 62, 62,
   66, 67, 68, 69, 70, 71, 72, 73, 2, 75, 48, 77, 78, 79, 80, 81, 9, 83, 84, 85, 2, 2,
   88, 88, 88, 91, 92, 93, 19, 17, 96, 17, 98, 99, 99, 99, 99, 99, 99]

/-- The output root numbers of the two decoded paths, in lower position order. -/
def exampleRootTable (second : Bool) : List ℕ := if second then secondRoots else firstRoots

/-- The root number displayed for an output. -/
def exampleRootAt (second : Bool) (i : Fin 105) : ℕ := (exampleRootTable second)[i.val]?.getD i.val

/-- The chart index of the anchor displayed for an output. -/
def exampleLabelAnchorIndex (second : Bool) (i : Fin 105) : Fin 105 :=
  ⟨exampleRootAt second i % 105, Nat.mod_lt _ (by decide)⟩

/-- The displayed anchor map on lower triangular positions. -/
noncomputable def exampleLabelAnchors (second : Bool) (e : LowerPos 14) : LowerPos 14 :=
  examplePosition (exampleLabelAnchorIndex second (examplePosition.symm e))

/-- The two displayed anchor maps are bounded, idempotent, and each leaves sixty nonanchors. -/
def ExampleTableAnchorConditions (second : Bool) : Prop :=
  (∀ e : Fin 105, exampleRootAt second e < 105 ∧ exampleLabelAnchorIndex second e ≤ e ∧
    exampleLabelAnchorIndex second (exampleLabelAnchorIndex second e) =
      exampleLabelAnchorIndex second e) ∧
  Fintype.card {e : Fin 105 // exampleLabelAnchorIndex second e ≠ e} = 60

/-- Both literal anchor tables meet the label's anchor conditions. -/
theorem exampleTableAnchorConditions (second : Bool) : ExampleTableAnchorConditions second := by
  unfold ExampleTableAnchorConditions
  cases second <;> decide +kernel

/-- The anchor of a position is the position of its tabulated anchor index. -/
theorem exampleLabelAnchors_position (second : Bool) (i : Fin 105) :
    exampleLabelAnchors second (examplePosition i) =
      examplePosition (exampleLabelAnchorIndex second i) := by
  simp only [exampleLabelAnchors, OrderIso.symm_apply_apply]

end Counting.RankExample
