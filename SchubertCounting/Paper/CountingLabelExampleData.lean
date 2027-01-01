module

public import SchubertCounting.Paper.CountingExamples
public import SchubertCounting.Paper.CountingLabel
public import SchubertCounting.Paper.CountingLabelSpace

/-! # The concrete label in the three-by-three example -/

@[expose] public section

namespace Counting

open Matrix

/-- The lower position `(1, 1)` of the three-by-three example. -/
abbrev ex1Pos11 : LowerPos 3 := LowerPos.mk 0 0 (by decide)
/-- The lower position `(3, 1)` of the three-by-three example. -/
abbrev ex1Pos31 : LowerPos 3 := LowerPos.mk 2 0 (by decide)
/-- The lower position `(3, 2)` of the three-by-three example. -/
abbrev ex1Pos32 : LowerPos 3 := LowerPos.mk 2 1 (by decide)
/-- The lower position `(3, 3)` of the three-by-three example. -/
abbrev ex1Pos33 : LowerPos 3 := LowerPos.mk 2 2 (by decide)

/-- The only nonsingleton blocks are `{11,31}` and `{32,33}`. -/
def ex1ExampleLabel : Label 3 2 :=
  ⟨fun p => if p = ex1Pos31 then ex1Pos11 else if p = ex1Pos33 then ex1Pos32 else p,
    fun p j => if p = ex1Pos31 ∧ j.val = 0 then 1 else if p = ex1Pos33 ∧ j.val = 1 then -1 else 0⟩

private theorem ex1_nonanchor_card : Fintype.card ex1ExampleLabel.NonAnchor = 2 := by
  decide

private def ex1_nonanchor (i : Fin 2) : ex1ExampleLabel.NonAnchor :=
  if i.val = 0 then ⟨ex1Pos31, by decide⟩ else ⟨ex1Pos33, by decide⟩

private theorem ex1_nonanchor_mono : StrictMono ex1_nonanchor := by
  show ∀ i j : Fin 2, i < j → ex1_nonanchor i < ex1_nonanchor j
  decide

private theorem ex1_nonanchor_surj : Function.Surjective ex1_nonanchor := by
  rintro ⟨p, hp⟩
  by_cases h31 : p = ex1Pos31
  · exact ⟨0, Subtype.ext h31.symm⟩
  by_cases h33 : p = ex1Pos33
  · exact ⟨1, Subtype.ext h33.symm⟩
  simp [ex1ExampleLabel, h31, h33] at hp

private theorem ex1_nonanchorAt (i : Fin 2) :
    ex1ExampleLabel.nonAnchorAt ex1_nonanchor_card i = (ex1_nonanchor i).val := by
  let e := StrictMono.orderIsoOfSurjective ex1_nonanchor ex1_nonanchor_mono ex1_nonanchor_surj
  have h : Fintype.orderIsoFinOfCardEq ex1ExampleLabel.NonAnchor ex1_nonanchor_card = e :=
    Subsingleton.elim _ _
  unfold Label.nonAnchorAt
  rw [h, StrictMono.coe_orderIsoOfSurjective]

/-- The exponent rows for positions `31` and `33` are `(1,0)` and `(0,-1)`. -/
theorem ex1_example_exponentMatrix :
    ex1ExampleLabel.exponentMatrix = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  simp only [Label.exponentMatrix, ex1_nonanchor_card, ↓reduceDIte, ex1_nonanchorAt]
  fin_cases i <;> fin_cases j <;> decide

/-- The specified partition and rows meet all the label conditions. -/
theorem ex1_example_isLabel : ex1ExampleLabel.IsLabel ex1Z := by
  refine ⟨by decide, by decide, by decide, ex1_nonanchor_card, ?_, by decide, ?_⟩
  · intro e he
    have hn31 : e ≠ ex1Pos31 := fun h => (by decide : ex1ExampleLabel.anchor ex1Pos31 ≠ ex1Pos31)
      (h ▸ he)
    have hn33 : e ≠ ex1Pos33 := fun h => (by decide : ex1ExampleLabel.anchor ex1Pos33 ≠ ex1Pos33)
      (h ▸ he)
    funext j
    simp [ex1ExampleLabel, hn31, hn33]
  · rw [ex1_example_exponentMatrix, Matrix.det_fin_two_of]
    norm_num

/-- The concrete label of the three-by-three example has weight one. -/
theorem ex1_example_label_weight : ex1ExampleLabel.weight = 1 := by
  rw [Label.weight, ex1_example_exponentMatrix]
  exact ex1_weight

end Counting
