module

public import SchubertCounting.Paper.CountingSpanClearStep
public import SchubertCounting.Paper.CountingSpanValue

/-! # Values of leading row entries

At the first disagreement between three rows, the triangle of differences has two equal
leading values. This is the valuation identity in the braid relation for the swap lifts.
-/

@[expose] public section

namespace Counting

variable {ι K Γ : Type*} [LinearOrder ι] [Fintype ι] [DivisionRing K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

omit [Fintype ι] in
/-- A row with a first nonzero column is nonzero. -/
theorem RowBegins.ne_zero {x : ι → K} {j : ι} (hx : RowBegins x j) : x ≠ 0 :=
  fun h => hx.1 (by simp [h])

/-- The value of a nonzero row's leading entry, extended by zero at the zero row. -/
noncomputable def leadingRowValue (ν : AddValuation K (WithTop Γ)) (x : ι → K) : Γ := by
  classical
  exact if h : x ≠ 0 then val0 ν (x (rowLead x h)) else 0

/-- The leading value can be read at any certified leading column. -/
theorem leadingRowValue_of_begins (ν : AddValuation K (WithTop Γ)) {x : ι → K} {j : ι}
    (hx : RowBegins x j) : leadingRowValue ν x = val0 ν (x j) := by
  rw [leadingRowValue, dite_eq_left hx.ne_zero, (rowBegins_lead hx.ne_zero).unique hx]

/-- Multiplication by a nonzero scalar adds its value to the leading value. -/
theorem leadingRowValue_smul (ν : AddValuation K (WithTop Γ)) {x : ι → K}
    (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    leadingRowValue ν (c • x) = val0 ν c + leadingRowValue ν x := by
  obtain ⟨j, hj⟩ := exists_rowBegins hx
  rw [leadingRowValue_of_begins ν (hj.smul hc), leadingRowValue_of_begins ν hj]
  exact val0_mul ν hc hj.1

/-- Negating a row preserves its leading value. -/
theorem leadingRowValue_neg (ν : AddValuation K (WithTop Γ)) (x : ι → K) :
    leadingRowValue ν (-x) = leadingRowValue ν x := by
  by_cases h : x = 0
  · simp [h]
  · have h₀ : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    rw [← neg_one_smul K x, leadingRowValue_smul ν h h₀, val0_neg, val0_one, zero_add]

/-- The sum of rows beginning at different columns inherits the earlier leading value. -/
theorem leadingRowValue_add_of_lt (ν : AddValuation K (WithTop Γ)) {x y : ι → K}
    {a b : ι} (hx : RowBegins x a) (hy : RowBegins y b) (h : a < b) :
    leadingRowValue ν (x + y) = leadingRowValue ν x := by
  rw [leadingRowValue_of_begins ν (hx.add_of_lt hy h), leadingRowValue_of_begins ν hx]
  simp [hy.2 a h]

/-- Among a pair of nonzero rows and their nonzero sum, two leading values agree. -/
theorem leadingRowValue_two_eq (ν : AddValuation K (WithTop Γ)) {x y : ι → K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    leadingRowValue ν x = leadingRowValue ν y ∨
      leadingRowValue ν y = leadingRowValue ν (x + y) ∨
      leadingRowValue ν (x + y) = leadingRowValue ν x := by
  obtain ⟨a, ha⟩ := exists_rowBegins hx
  obtain ⟨b, hb⟩ := exists_rowBegins hy
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact Or.inr (Or.inr (leadingRowValue_add_of_lt ν ha hb hab))
  · by_cases hz : (x + y) a = 0
    · refine Or.inl ?_
      rw [leadingRowValue_of_begins ν ha, leadingRowValue_of_begins ν hb]
      have hneg : x a = -y a := eq_neg_iff_add_eq_zero.mpr hz
      simp [hneg]
    · have hlead : RowBegins (x + y) a := ⟨hz, fun j hj => by simp [ha.2 j hj, hb.2 j hj]⟩
      rw [leadingRowValue_of_begins ν ha, leadingRowValue_of_begins ν hb,
        leadingRowValue_of_begins ν hlead]
      have he := val_two_eq_of_add_eq_zero ν
        (a := x a) (b := y a) (c := -((x + y) a)) (by simp)
      simp only [ν.map_neg] at he
      exact he.imp (congrArg fun v : WithTop Γ => v.untopD 0) fun h =>
        h.imp (congrArg fun v : WithTop Γ => v.untopD 0) (congrArg fun v : WithTop Γ => v.untopD 0)
  · exact Or.inr (Or.inl (by rw [add_comm]; exact (leadingRowValue_add_of_lt ν hb ha hab).symm))

end Counting
