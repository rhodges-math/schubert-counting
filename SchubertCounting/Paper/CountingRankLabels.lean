module

public import SchubertCounting.Paper.CountingRankLabelAnchorTables
public import SchubertCounting.Paper.CountingRankLabelFirstBounds
public import SchubertCounting.Paper.CountingRankLabelSecondBounds
public import SchubertCounting.Paper.CountingRankWeights
public import SchubertCounting.Paper.CountingConsistencyTestLabel

/-! # The two concrete labels of the rank-fourteen example -/

@[expose] public section

namespace Counting.RankExample

attribute [local irreducible] exampleU exampleV exampleZ exampleExponentMatrix exampleLabelAnchors

/-- Each recorded anchor is the least position of its class. -/
theorem exampleLabelAnchors_le (second : Bool) (e : LowerPos 14) :
    exampleLabelAnchors second e ≤ e := by
  obtain ⟨i, rfl⟩ := examplePosition.surjective e
  rw [exampleLabelAnchors_position]
  exact examplePosition.le_iff_le.2 (((exampleTableAnchorConditions second).1 i).2.1)

/-- The recorded root is itself an anchor. -/
theorem exampleLabelAnchors_idem (second : Bool) (e : LowerPos 14) :
    exampleLabelAnchors second (exampleLabelAnchors second e) = exampleLabelAnchors second e := by
  obtain ⟨i, rfl⟩ := examplePosition.surjective e
  rw [exampleLabelAnchors_position, exampleLabelAnchors_position,
    ((exampleTableAnchorConditions second).1 i).2.2]

private theorem example_nonAnchor_card (second : Bool) :
    Fintype.card (Label.ofAnchor (d := exampleParamCount) (exampleLabelAnchors second)).NonAnchor =
      exampleParamCount := by
  let p (i : Fin 105) := exampleLabelAnchorIndex second i ≠ i
  let q (e : LowerPos 14) := exampleLabelAnchors second e ≠ e
  have h (i : Fin 105) : p i ↔ q (examplePosition i) := by
    dsimp only [p, q]
    rw [exampleLabelAnchors_position]
    exact (not_congr examplePosition.injective.eq_iff).symm
  let eqv := examplePosition.toEquiv.subtypeEquiv (p := p) (q := q) h
  exact ((Fintype.card_congr eqv.symm).trans
    (exampleTableAnchorConditions second).2).trans example_numParams.symm

/-- The displayed exponent matrix, indexed by the parameters of the charts. -/
def exampleLabelMatrix (second : Bool) : Matrix (Fin exampleParamCount) (Fin exampleParamCount) ℤ :=
  (exampleExponentMatrix second).submatrix (Fin.cast example_numParams) (Fin.cast example_numParams)

private theorem exampleLabelMatrix_apply (second : Bool) (i j : Fin exampleParamCount) :
    exampleLabelMatrix second i j =
      exampleExponentMatrix second (i.cast example_numParams) (j.cast example_numParams) := rfl

/-- The label constructed from a decoded path and its propagated exponent rows. -/
noncomputable def exampleLabel (second : Bool) : Label 14 exampleParamCount :=
  Label.ofData (exampleLabelAnchors second) (exampleLabelMatrix second)

/-- The constructed label's exponent matrix is exactly the displayed matrix. -/
theorem exampleLabel_exponentMatrix (second : Bool) :
    (exampleLabel second).exponentMatrix = exampleLabelMatrix second :=
  exponentMatrix_ofData _ _ (example_nonAnchor_card second)

private theorem det_submatrix_finCast {d m : ℕ} (h : d = m) (A : Matrix (Fin m) (Fin m) ℤ) :
    (A.submatrix (Fin.cast h) (Fin.cast h)).det = A.det := by
  subst d
  rfl

/-- Reindexing the displayed exponents by chart columns preserves the signed determinant. -/
theorem exampleLabel_det (second : Bool) :
    (exampleLabel second).exponentMatrix.det = (exampleExponentMatrix second).det := by
  rw [exampleLabel_exponentMatrix]
  exact det_submatrix_finCast example_numParams (exampleExponentMatrix second)

private theorem example_exponents_bounded (second : Bool) (i j : Fin 60) :
    |exampleExponentMatrix second i j| ≤ (45 : ℤ) := by
  cases second
  · exact first_example_exponents_bounded i j
  · exact second_example_exponents_bounded i j

/-- Both decoded paths give labels for the rank-fourteen lower fixed flag of the example. -/
theorem exampleLabel_isLabel (second : Bool) : (exampleLabel second).IsLabel exampleZ := by
  let L := exampleLabel second
  have hc := example_nonAnchor_card second
  have hNon : Fintype.card L.NonAnchor = exampleParamCount := hc
  have hA := Fintype.card_subtype_compl (fun e : LowerPos 14 => L.anchor e = e)
  change Fintype.card L.NonAnchor = numLower 14 - Fintype.card L.Anchor at hA
  have hCard : Fintype.card L.Anchor = Fintype.card (AllowedPos exampleZ) := by
    rw [example_card_allowedPos]
    have hNatural : numLower 14 - Fintype.card L.Anchor = 60 :=
      hA.symm.trans (hNon.trans example_numParams)
    rw [example_numLower] at hNatural
    omega
  refine ⟨exampleLabelAnchors_le second, exampleLabelAnchors_idem second, hCard, hNon, ?_, ?_, ?_⟩
  · exact fun _ he => ofData_row_anchor (exampleLabelMatrix second) he
  · intro e i
    by_cases he : exampleLabelAnchors second e = e
    · change |(Label.ofData _ (exampleLabelMatrix second)).row e i| ≤ _
      rw [ofData_row_anchor (exampleLabelMatrix second) he, Pi.zero_apply,
        abs_zero, example_card_allowedPos]
      decide
    · change |(Label.ofData _ (exampleLabelMatrix second)).row e i| ≤ _
      rw [ofData_row (exampleLabelMatrix second) hc he, example_card_allowedPos]
      let k := (Fintype.orderIsoFinOfCardEq _ hc).symm ⟨e, he⟩
      change |exampleLabelMatrix second k i| ≤ (45 : ℤ)
      rw [exampleLabelMatrix_apply]
      exact example_exponents_bounded second (k.cast example_numParams) (i.cast example_numParams)
  · rw [exampleLabel_det]
    cases second
    · simp only [first_exponent_det]
      decide
    · simp only [second_exponent_det]
      decide

/-- In nonanchor order the rows and columns are read from the two path computations. -/
theorem exampleLabel_nonanchorRow (second : Bool) (i j : Fin exampleParamCount) :
    (exampleLabel second).row
        ((exampleLabel second).nonAnchorAt (exampleLabel_isLabel second).card_nonAnchor i) j =
      exampleExponentMatrix second (i.cast example_numParams) (j.cast example_numParams) := by
  rw [← Label.exponentMatrix_apply (exampleLabel_isLabel second), exampleLabel_exponentMatrix]
  exact exampleLabelMatrix_apply second i j

/-- The two concrete labels have respective weights two and one. -/
theorem exampleLabel_weight_pair :
    (exampleLabel false).weight = 2 ∧ (exampleLabel true).weight = 1 := by
  simpa only [Label.weight, exampleLabel_det] using example_weight_pair

end Counting.RankExample
