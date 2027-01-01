module

public import SchubertCounting.Paper.CountingSpanRowValue

/-! # The valuation correction for a row pair

The change in the second pivot's value is zero when the initial columns differ.
When they agree it is the leading value of the difference of the normalized rows.
-/

@[expose] public section

namespace Counting

variable {ι K Γ : Type*} [LinearOrder ι] [Fintype ι] [DivisionRing K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The pivot value of a row after the columns occupied by earlier rows have been cleared. -/
noncomputable def rowPivotValue (ν : AddValuation K (WithTop Γ))
    (W : Submodule K (ι → K)) (r : ι → K) : Γ := leadingRowValue ν (clearRow W r)

/-- The correction to the value of a pivot due to the immediately preceding row. -/
noncomputable def rowPairDefect (ν : AddValuation K (WithTop Γ))
    (W : Submodule K (ι → K)) (r s : ι → K) : Γ :=
  rowPivotValue ν (W ⊔ Submodule.span K {r}) s - rowPivotValue ν W s

/-- Normalize a row by its entry in the indicated column, using left multiplication. -/
def normalizeRow (x : ι → K) (a : ι) : ι → K := (x a)⁻¹ • x

variable {W : Submodule K (ι → K)} {r s : ι → K}

/-- Different initial columns leave the second value unchanged. -/
theorem rowPairDefect_eq_zero (ν : AddValuation K (WithTop Γ)) {a b : ι}
    (hr : RowBegins (clearRow W r) a) (hs : RowBegins (clearRow W s) b) (hab : a ≠ b) :
    rowPairDefect ν W r s = 0 := by
  rw [rowPairDefect, sub_eq_zero, rowPivotValue, rowPivotValue, clearRow_sup_span hr]
  rcases lt_or_gt_of_ne hab with h | h
  · simp [hs.2 a h]
  · let c := clearRow W s a * (clearRow W r a)⁻¹
    change leadingRowValue ν (clearRow W s - c • clearRow W r) =
      leadingRowValue ν (clearRow W s)
    by_cases hz : c = 0
    · simp [hz]
    · rw [sub_eq_add_neg, ← neg_smul]
      exact leadingRowValue_add_of_lt ν hs (hr.smul (neg_ne_zero.mpr hz)) h

/-- For a shared initial column the new clear is a multiple of the normalized difference. -/
theorem clearRow_sup_span_normalize {a : ι} (hr : RowBegins (clearRow W r) a)
    (hs : RowBegins (clearRow W s) a) :
    clearRow (W ⊔ Submodule.span K {r}) s = clearRow W s a •
      (normalizeRow (clearRow W s) a - normalizeRow (clearRow W r) a) := by
  rw [clearRow_sup_span hr]
  simp only [normalizeRow, smul_sub, smul_smul, mul_inv_cancel₀ hs.1, one_smul]

/-- Two independent rows with the same initial column have distinct normalizations. -/
theorem normalizeRow_sub_ne_zero {a : ι} (hr : RowBegins (clearRow W r) a)
    (hs : RowBegins (clearRow W s) a) (hne : s ∉ W ⊔ Submodule.span K {r}) :
    normalizeRow (clearRow W s) a - normalizeRow (clearRow W r) a ≠ 0 := by
  intro hz
  apply hne
  apply clearRow_eq_zero_iff.mp
  simp [clearRow_sup_span_normalize hr hs, hz]

/-- A shared initial column gives the leading value of the normalized difference. -/
theorem rowPairDefect_eq_normalize (ν : AddValuation K (WithTop Γ)) {a : ι}
    (hr : RowBegins (clearRow W r) a) (hs : RowBegins (clearRow W s) a)
    (hne : s ∉ W ⊔ Submodule.span K {r}) :
    rowPairDefect ν W r s =
      leadingRowValue ν (normalizeRow (clearRow W s) a - normalizeRow (clearRow W r) a) := by
  simp only [rowPairDefect, rowPivotValue, clearRow_sup_span_normalize hr hs,
    leadingRowValue_smul ν (normalizeRow_sub_ne_zero hr hs hne) hs.1,
    leadingRowValue_of_begins ν hs, add_sub_cancel_left]

/-- The correction for two independent rows is symmetric in their order. -/
theorem rowPairDefect_comm (ν : AddValuation K (WithTop Γ)) (hr : r ∉ W) (hs : s ∉ W)
    (hrs : s ∉ W ⊔ Submodule.span K {r}) (hsr : r ∉ W ⊔ Submodule.span K {s}) :
    rowPairDefect ν W r s = rowPairDefect ν W s r := by
  obtain ⟨a, ha⟩ := exists_rowBegins (mt clearRow_eq_zero_iff.mp hr)
  obtain ⟨b, hb⟩ := exists_rowBegins (mt clearRow_eq_zero_iff.mp hs)
  by_cases h : a = b
  · subst b
    rw [rowPairDefect_eq_normalize ν ha hb hrs, rowPairDefect_eq_normalize ν hb ha hsr,
      ← leadingRowValue_neg ν (normalizeRow (clearRow W r) a - normalizeRow (clearRow W s) a),
      neg_sub]
  · rw [rowPairDefect_eq_zero ν ha hb h, rowPairDefect_eq_zero ν hb ha (fun e => h e.symm)]

/-- Of the three pair corrections among the next three independent rows, two coincide. -/
theorem rowPairDefect_two_eq (ν : AddValuation K (WithTop Γ)) {t : ι → K}
    (hr : r ∉ W) (hs : s ∉ W) (ht : t ∉ W)
    (hrs : s ∉ W ⊔ Submodule.span K {r}) (hrt : t ∉ W ⊔ Submodule.span K {r})
    (hst : t ∉ W ⊔ Submodule.span K {s}) :
    rowPairDefect ν W r s = rowPairDefect ν W s t ∨
      rowPairDefect ν W s t = rowPairDefect ν W r t ∨
      rowPairDefect ν W r t = rowPairDefect ν W r s := by
  obtain ⟨a, ha⟩ := exists_rowBegins (mt clearRow_eq_zero_iff.mp hr)
  obtain ⟨b, hb⟩ := exists_rowBegins (mt clearRow_eq_zero_iff.mp hs)
  obtain ⟨c, hc⟩ := exists_rowBegins (mt clearRow_eq_zero_iff.mp ht)
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      rw [rowPairDefect_eq_normalize ν ha hb hrs, rowPairDefect_eq_normalize ν ha hc hrt,
        rowPairDefect_eq_normalize ν hb hc hst]
      have hsum : (normalizeRow (clearRow W s) a - normalizeRow (clearRow W r) a) +
          (normalizeRow (clearRow W t) a - normalizeRow (clearRow W s) a) =
            normalizeRow (clearRow W t) a - normalizeRow (clearRow W r) a := by abel
      simpa only [hsum] using leadingRowValue_two_eq ν
        (normalizeRow_sub_ne_zero ha hb hrs) (normalizeRow_sub_ne_zero hb hc hst)
    · exact Or.inr (Or.inl
        ((rowPairDefect_eq_zero ν hb hc hac).trans (rowPairDefect_eq_zero ν ha hc hac).symm))
  · by_cases hbc : b = c
    · subst c
      exact Or.inr (Or.inr
        ((rowPairDefect_eq_zero ν ha hc hab).trans (rowPairDefect_eq_zero ν ha hb hab).symm))
    · exact Or.inl
        ((rowPairDefect_eq_zero ν ha hb hab).trans (rowPairDefect_eq_zero ν hb hc hbc).symm)

end Counting
