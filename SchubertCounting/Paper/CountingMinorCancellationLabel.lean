module

public import SchubertCounting.Paper.CountingMinorCancellationExample
public import SchubertCounting.Paper.CountingAdmissible

/-! # The explicit weight-one label of the cancelled minor -/

@[expose] public section

namespace Counting

open Matrix

/-- The lower position `(1, 1)` of the four-by-four example. -/
abbrev ex2Pos11 : LowerPos 4 := LowerPos.mk 0 0 (by decide)
/-- The lower position `(2, 1)` of the four-by-four example. -/
abbrev ex2Pos21 : LowerPos 4 := LowerPos.mk 1 0 (by decide)
/-- The lower position `(2, 2)` of the four-by-four example. -/
abbrev ex2Pos22 : LowerPos 4 := LowerPos.mk 1 1 (by decide)
/-- The lower position `(3, 1)` of the four-by-four example. -/
abbrev ex2Pos31 : LowerPos 4 := LowerPos.mk 2 0 (by decide)
/-- The lower position `(3, 2)` of the four-by-four example. -/
abbrev ex2Pos32 : LowerPos 4 := LowerPos.mk 2 1 (by decide)
/-- The lower position `(3, 3)` of the four-by-four example. -/
abbrev ex2Pos33 : LowerPos 4 := LowerPos.mk 2 2 (by decide)
/-- The lower position `(4, 1)` of the four-by-four example. -/
abbrev ex2Pos41 : LowerPos 4 := LowerPos.mk 3 0 (by decide)
/-- The lower position `(4, 2)` of the four-by-four example. -/
abbrev ex2Pos42 : LowerPos 4 := LowerPos.mk 3 1 (by decide)
/-- The lower position `(4, 3)` of the four-by-four example. -/
abbrev ex2Pos43 : LowerPos 4 := LowerPos.mk 3 2 (by decide)
/-- The lower position `(4, 4)` of the four-by-four example. -/
abbrev ex2Pos44 : LowerPos 4 := LowerPos.mk 3 3 (by decide)

/-- The nonsingleton blocks are `{11,21}`, `{31,32,33}` and `{42,43}`.
Their monomials are `x`, `y₁⁻¹`, `(y₁y₂)⁻¹` and `y₁/(y₂y₃)`. -/
def ex2ExampleLabel : Label 4 4 :=
  ⟨fun p => if p = ex2Pos21 then ex2Pos11 else
      if p = ex2Pos32 ∨ p = ex2Pos33 then ex2Pos31 else
      if p = ex2Pos43 then ex2Pos42 else p,
    fun p => if p = ex2Pos21 then ![1, 0, 0, 0] else
      if p = ex2Pos32 then ![0, -1, 0, 0] else
      if p = ex2Pos33 then ![0, -1, -1, 0] else
      if p = ex2Pos43 then ![0, 1, -1, -1] else 0⟩

/-- The example label as a label with the number of parameters of the chart. -/
abbrev ex2ChartLabel : Label 4 (numParams ex2A ex2A' ex2Z) := ex2ExampleLabel

/-- The anchors of the example label are the positions `11, 22, 31, 41, 42, 44`. -/
theorem ex2_example_anchor_positions (p : LowerPos 4) :
    ex2ExampleLabel.anchor p = p ↔ p = ex2Pos11 ∨ p = ex2Pos22 ∨ p = ex2Pos31 ∨
      p = ex2Pos41 ∨ p = ex2Pos42 ∨ p = ex2Pos44 := by
  exact (show ∀ p : LowerPos 4, ex2ExampleLabel.anchor p = p ↔
    p = ex2Pos11 ∨ p = ex2Pos22 ∨ p = ex2Pos31 ∨ p = ex2Pos41 ∨ p = ex2Pos42 ∨
      p = ex2Pos44 from by decide) p

private theorem ex2_nonanchor_card : Fintype.card ex2ExampleLabel.NonAnchor = 4 := by
  decide

private def ex2_nonanchor : Fin 4 → ex2ExampleLabel.NonAnchor :=
  ![⟨ex2Pos21, by decide⟩, ⟨ex2Pos32, by decide⟩,
    ⟨ex2Pos33, by decide⟩, ⟨ex2Pos43, by decide⟩]

private theorem ex2_nonanchor_mono : StrictMono ex2_nonanchor := by
  show ∀ i j : Fin 4, i < j → ex2_nonanchor i < ex2_nonanchor j
  decide

private theorem ex2_nonanchor_surj : Function.Surjective ex2_nonanchor := by
  show ∀ p : ex2ExampleLabel.NonAnchor, ∃ i : Fin 4, ex2_nonanchor i = p
  decide

private theorem ex2_nonanchorAt (i : Fin 4) :
    ex2ExampleLabel.nonAnchorAt ex2_nonanchor_card i = (ex2_nonanchor i).val := by
  let e := StrictMono.orderIsoOfSurjective ex2_nonanchor ex2_nonanchor_mono ex2_nonanchor_surj
  have h : Fintype.orderIsoFinOfCardEq ex2ExampleLabel.NonAnchor ex2_nonanchor_card = e :=
    Subsingleton.elim _ _
  unfold Label.nonAnchorAt
  rw [h, StrictMono.coe_orderIsoOfSurjective]

/-- The exponent matrix in the chart's order `x, y₁, y₂, y₃`. -/
theorem ex2_example_exponentMatrix :
    ex2ExampleLabel.exponentMatrix =
      (!![1, 0, 0, 0; 0, -1, 0, 0; 0, -1, -1, 0; 0, 1, -1, -1] : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  simp only [Label.exponentMatrix, ex2_nonanchorAt]
  fin_cases i <;> fin_cases j <;> decide

/-- The exponent matrix of the example label has determinant `-1`. -/
theorem ex2_example_label_det : ex2ExampleLabel.exponentMatrix.det = -1 := by
  rw [ex2_example_exponentMatrix]
  decide +kernel

/-- The example label is a label for the chart. -/
theorem ex2_example_isLabel : ex2ExampleLabel.IsLabel ex2Z := by
  refine ⟨by decide, by decide, by decide, ex2_nonanchor_card, ?_, by decide, ?_⟩
  · intro e he
    funext j
    exact (show ∀ p : LowerPos 4, ∀ i : Fin 4, ex2ExampleLabel.anchor p = p →
      ex2ExampleLabel.row p i = 0 from by decide) e j he
  · rw [ex2_example_label_det]
    decide

/-- The example label, read with the parameters of the chart, is a label. -/
theorem ex2_chart_isLabel : ex2ChartLabel.IsLabel ex2Z := ex2_example_isLabel

/-- The literal label has determinant weight one. -/
theorem ex2_example_label_weight : ex2ExampleLabel.weight = 1 := by
  simp only [Label.weight, ex2_example_label_det, Int.natAbs_neg, Int.natAbs_one]

/-- Solving the integer exponent rows gives the four displayed orders. -/
theorem ex2_example_label_values {b : ℕ} (ω : LowerPos 4 → Fin b → ℚ) :
    ex2ExampleLabel.values ω = ex2CancellationValues ω := by
  symm
  apply Label.values_unique ex2_example_isLabel ω
  intro p hp
  obtain ⟨i, hi⟩ := ex2ExampleLabel.exists_nonAnchorAt ex2_nonanchor_card hp
  rw [← hi, ex2_nonanchorAt]
  fin_cases i
  · change rowVal (ex2CancellationValues ω) ![1, 0, 0, 0] = ω ex2Pos21 - ω ex2Pos11
    simp [rowVal, Fin.sum_univ_four, ex2CancellationValues]
  · change rowVal (ex2CancellationValues ω) ![0, -1, 0, 0] = ω ex2Pos32 - ω ex2Pos31
    simp [rowVal, Fin.sum_univ_four, ex2CancellationValues, neg_sub]
  · change rowVal (ex2CancellationValues ω) ![0, -1, -1, 0] = ω ex2Pos33 - ω ex2Pos31
    simp [rowVal, Fin.sum_univ_four, ex2CancellationValues]
  · change rowVal (ex2CancellationValues ω) ![0, 1, -1, -1] = ω ex2Pos43 - ω ex2Pos42
    simp [rowVal, Fin.sum_univ_four, ex2CancellationValues]
    abel

end Counting
