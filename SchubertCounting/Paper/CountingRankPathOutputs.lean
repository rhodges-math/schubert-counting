module

public import SchubertCounting.Paper.CountingRankWalkComponents
public import SchubertCounting.Paper.CountingRankOutputValuations
public import SchubertCounting.Paper.CountingRankMongeCoordinates
public import SchubertCounting.Paper.CountingRankPathValues
public import SchubertCounting.Paper.CountingRankUpdateIncidence

/-! # The original variables and incidence outputs of the two paths -/

@[expose] public section

namespace Counting.RankExample

open PathValuation SeriesFields IterPuiseux

local notation "N" => numLower 14
local notation "K" => IterPuiseux N
local notation "ν" => IterPuiseux.val N

/-- The scale of the variable at a traversal position. -/
noncomputable def exampleWalkScale (second : Bool) (i : Fin 412) : K :=
  profileScale second (exampleWalkProfile second i)

/-- Convert an assignment of normalized variables to the original register state. -/
noncomputable def exampleWalkAssignment (second : Bool) (y : Fin 412 → K) (j : ℕ) : K :=
  let i := (exampleWalkEquiv second).symm ⟨j % 412, Nat.mod_lt _ (by decide)⟩
  exampleWalkScale second i * y i

/-- Unscaling and reindexing at a genuine traversal vertex. -/
theorem exampleWalkAssignment_at (second : Bool) (y : Fin 412 → K) (i : Fin 412) :
    exampleWalkAssignment second y (exampleWalkEquiv second i).val =
      exampleWalkScale second i * y i := by
  have he : (⟨(exampleWalkEquiv second i).val % 412, Nat.mod_lt _ (by decide)⟩ : Fin 412) =
      exampleWalkEquiv second i := Fin.ext (Nat.mod_eq_of_lt (exampleWalkEquiv second i).isLt)
  simp only [exampleWalkAssignment, he, Equiv.symm_apply_apply]

/-- Compare the profile used by a lower-triangle output with the same
profile in traversal order. -/
theorem exampleWalkProfile_at_output (second : Bool) (i : Fin 105) :
    exampleWalkProfile second (exampleWalkOutput second i) = exampleOutputProfile second i := by
  have h := exampleWalkProfile_lookup second (exampleWalkOutput second i)
  rw [← exampleWalkEquiv_vertex, exampleWalkOutput_vertex] at h
  have hi : i.val < exampleOutputs.length := example_update_counts.2.2.2.symm ▸ i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at h
  unfold exampleOutputProfile
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  change _ = (walkProfileAt (walkProfileTable second) exampleOutputs[i.val]).getD ⟨i.val, []⟩
  rw [h, Option.getD_some]

/-- The checked orders make the scale of each final output have its standard Monge value. -/
theorem exampleWalkScale_output_value {second : Bool} (h : CheckedValuationPath second)
    (i : Fin 105) :
    ν (exampleWalkScale second (exampleWalkOutput second i)) =
      ((toLex (stdWeight (examplePosition i)) : Lex (Fin N → ℚ)) : WithTop (Lex (Fin N → ℚ))) := by
  rw [exampleWalkScale, exampleWalkProfile_at_output, profileScale, IterPuiseux.val_monomial]
  apply congrArg (fun w : Fin N → ℚ => ((toLex w : Lex (Fin N → ℚ)) : WithTop (Lex (Fin N → ℚ))))
  funext j
  let k := j.cast example_numLower
  have he := congrFun (exampleOutput_order h i) k
  have hx :
      profileValue second (exampleOutputProfile second i) k = scale second * mongeRow i k := by
    change scale second * rowAt mongeRow (exampleOutputProfile second i).root k +
      exponentValue second (exampleOutputProfile second i) k = _
    have hOrder : exponentValue second (exampleOutputProfile second i) k =
        scale second * (mongeRow i k - rowAt mongeRow (exampleOutputProfile second i).root k) := by
      simpa only [orderTarget, rowAt, i.isLt, ↓reduceDIte] using he
    rw [hOrder]
    ring
  rw [unscaleRow, show j.cast example_numLower = k from rfl, hx, Int.cast_mul,
    mul_div_cancel_left₀ _ (scale_pos second).ne']
  exact (mongeRow_eq_stdWeight i k).trans (congrArg (stdWeight (examplePosition i)) (Fin.ext rfl))

/-- The result of the register replay is precisely the unscaled terminal
variable of the corresponding path. -/
theorem exampleWalkAssignment_final (second : Bool) (y : Fin 412 → K) (i : Fin 105) :
    exampleFinalRead (exampleWalkAssignment second y) (examplePosition i) =
      exampleWalkScale second (exampleWalkOutput second i) * y (exampleWalkOutput second i) := by
  have hi : i.val < exampleOutputs.length := example_update_counts.2.2.2.symm ▸ i.isLt
  have hIdx : (posIdx 14 (examplePosition i)).val = i.val := by
    rw [examplePosition, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    rfl
  have hPos : (posIdx 14 (examplePosition i)).val < exampleOutputs.length := hIdx.symm ▸ hi
  have hGet : exampleOutputs.get ⟨(posIdx 14 (examplePosition i)).val, hPos⟩ =
      exampleOutputs.get ⟨i.val, hi⟩ :=
    congrArg (List.get exampleOutputs) (Fin.ext hIdx)
  have hv := exampleWalkAssignment_at second y (exampleWalkOutput second i)
  rw [exampleWalkOutput_vertex, List.getElem?_eq_getElem hi, Option.getD_some] at hv
  calc
    _ = exampleWalkAssignment second y
        (exampleOutputs.get ⟨(posIdx 14 (examplePosition i)).val, hPos⟩) :=
      exampleFinalRead_eq _ _
    _ = exampleWalkAssignment second y (exampleOutputs.get ⟨i.val, hi⟩) :=
      congrArg (exampleWalkAssignment second y) hGet
    _ = _ := hv

end Counting.RankExample
