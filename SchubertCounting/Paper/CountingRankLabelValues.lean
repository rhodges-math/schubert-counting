module

public import SchubertCounting.Paper.CountingRankLabelProfileRows
public import SchubertCounting.Paper.CountingRankOutputValuations
public import SchubertCounting.Paper.CountingRankMongeCoordinates
public import SchubertCounting.Paper.CountingRankExponentValue

/-! # The checked parameter values are the canonical values of the concrete labels -/

@[expose] public section

namespace Counting.RankExample

open PathValuation Finset

/-- Divide the integral appendix parameter rows by the indicated determinant magnitude. -/
def exampleParameterValues (second : Bool) (i : Fin exampleParamCount)
    (j : Fin (numLower 14)) : ℚ :=
  (parameterRow second (i.cast example_numParams) (j.cast example_numLower) : ℚ) / scale second

private theorem exampleLabel_rowVal (second : Bool) (e : Fin 105) (j : Fin (numLower 14))
    (he : exampleAnchorIndex second e ≠ e) :
    rowVal (exampleParameterValues second) ((exampleLabel second).row (examplePosition e)) j =
      (exponentValue second (exampleOutputProfile second e) (j.cast example_numLower) : ℚ) /
        scale second := by
  have hRow (i : Fin exampleParamCount) := exampleLabel_profileRow second e i he
  simp only [rowVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRow,
    exampleParameterValues, ← mul_div_assoc, ← Finset.sum_div, exponentValue_eq_sum,
    Int.cast_sum, Int.cast_mul]
  apply congrArg (fun a : ℚ => a / scale second)
  exact Equiv.sum_comp (finCongr example_numParams) (fun i : Fin 60 =>
    ((exampleOutputProfile second e).exponent i.val : ℚ) *
      (parameterRow second i (j.cast example_numLower) : ℚ))

/-- The checked scaled rows recover the solution of the label's anchor equations
at the standard Monge weight itself. -/
theorem exampleParameterValues_eq_values {second : Bool} (h : CheckedValuationPath second) :
    exampleParameterValues second = (exampleLabel second).values stdWeight := by
  apply Label.values_unique (exampleLabel_isLabel second) stdWeight
  intro e hNe
  obtain ⟨i, rfl⟩ := examplePosition.surjective e
  have hi : exampleAnchorIndex second i ≠ i := fun hEq =>
    hNe ((exampleLabel_anchor_at second i).trans (congrArg examplePosition hEq))
  funext j
  let a := exampleAnchorIndex second i
  let k := j.cast example_numLower
  have hk : k.cast example_numLower.symm = j := Fin.ext rfl
  have hRoot : (exampleOutputProfile second i).root = a.val :=
    (exampleAnchorIndex_val (exampleAnchorConditions second) i).symm
  have hOrder := congrFun (exampleOutput_order h i) k
  have hOrder' : exponentValue second (exampleOutputProfile second i) k =
      scale second * (mongeRow i k - mongeRow a k) := by
    simpa only [orderTarget, hRoot, rowAt, i.isLt, a.isLt, ↓reduceDIte] using hOrder
  have hRational : (exponentValue second (exampleOutputProfile second i) k : ℚ) =
      (scale second : ℚ) * ((mongeRow i k : ℚ) - (mongeRow a k : ℚ)) := by
    exact_mod_cast hOrder'
  have hNonzero : (scale second : ℚ) ≠ 0 := by cases second <;> decide
  rw [exampleLabel_rowVal second i j hi, hRational, mul_div_cancel_left₀ _ hNonzero,
    mongeRow_eq_stdWeight, mongeRow_eq_stdWeight, hk, exampleLabel_anchor_at]
  rfl

end Counting.RankExample
