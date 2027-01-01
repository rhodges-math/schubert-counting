module

public import SchubertCounting.Paper.CountingRankForest
public import SchubertCounting.Paper.CountingFormulaDimension
public import SchubertCounting.Paper.CountingMembershipLabel

/-! # Numbered anchor data for the two rank-fourteen labels -/

@[expose] public section

namespace Counting.RankExample

open BruhatIntervals.TypeA

/-- The propagated profile at an output position. -/
def exampleOutputProfile (second : Bool) (e : Fin 105) : ExampleProfile :=
  let profiles := (pathProfiles second).getD #[]
  let v := exampleOutputs[e.val]?.getD 0
  profiles[v]?.join.getD ⟨e.val, []⟩

/-- The anchor returned by the traversal, as an index in the lower triangle. -/
def exampleAnchorIndex (second : Bool) (e : Fin 105) : Fin 105 :=
  ⟨(exampleOutputProfile second e).root % 105, Nat.mod_lt _ (by decide)⟩

/-- The numerical anchor map must stay in bounds, choose an earlier or equal
row, be idempotent, and have sixty nonanchor positions. -/
def ExampleAnchorConditions (second : Bool) : Prop :=
  (∀ e : Fin 105,
    (exampleOutputProfile second e).root < 105 ∧
      exampleAnchorIndex second e ≤ e ∧
      exampleAnchorIndex second (exampleAnchorIndex second e) = exampleAnchorIndex second e) ∧
  Fintype.card {e : Fin 105 // exampleAnchorIndex second e ≠ e} = 60

/-- There are 105 positions in the lower triangle at rank fourteen. -/
theorem example_numLower : numLower 14 = 105 := by
  rw [numLower_eq]
  decide +kernel

/-- There are 45 allowed source positions at the lower fixed flag. -/
theorem example_card_allowedPos : Fintype.card (AllowedPos exampleZ) = 45 := by
  rw [card_allowedPos, coxeterLength_eq_sum]
  decide +kernel

/-- The total number of parameters in the two charts. -/
abbrev exampleParamCount :=
  numParams (Fin.revPerm * exampleU) (Fin.revPerm * exampleV) exampleZ

/-- The chart dimension of the example is sixty. -/
theorem example_numParams : exampleParamCount = 60 := by
  unfold exampleParamCount numParams
  rw [← Incidence.chartSteps_length, ← Incidence.chartSteps_length,
    example_chart_lengths.1, example_chart_lengths.2]

/-- Convert a numbered output to its lower triangular position in the chart. -/
noncomputable def examplePosition : Fin 105 ≃o LowerPos 14 :=
  (Fin.castOrderIso example_numLower.symm).trans (posIdx 14).symm

/-- The anchor map on typed positions recovered from the traversal. -/
noncomputable def exampleAnchorMap (second : Bool) (e : LowerPos 14) : LowerPos 14 :=
  examplePosition (exampleAnchorIndex second (examplePosition.symm e))

/-- At a numbered position the typed anchor has exactly the recorded index. -/
theorem exampleAnchorMap_position (second : Bool) (i : Fin 105) :
    exampleAnchorMap second (examplePosition i) =
      examplePosition (exampleAnchorIndex second i) := by
  simp only [exampleAnchorMap, OrderIso.symm_apply_apply]

/-- The bounded root number is exactly the recorded anchor index. -/
theorem exampleAnchorIndex_val {second : Bool} (h : ExampleAnchorConditions second) (i : Fin 105) :
    (exampleAnchorIndex second i).val = (exampleOutputProfile second i).root :=
  Nat.mod_eq_of_lt (h.1 i).1

end Counting.RankExample
