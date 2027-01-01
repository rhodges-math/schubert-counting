module

public import SchubertCounting.Paper.CountingOrderIncidenceHolderSpec
public import SchubertCounting.Paper.CountingOrderIncidenceCoeffCode
public import SchubertCounting.Paper.CountingPrimeChartVarEq

/-!
# Numbering the two kinds of incidence pencil

The original coordinates are listed in the update order and then the
allowed-position order. The fresh variables come last. Their letters are
listed by observation row and extra column.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Incidence PrimeChart UpdSystem VecVer

variable {n : ℕ} {a b z : Equiv.Perm (Fin n)}

/-- The two groups of letters as one finite index in the coefficient code. -/
noncomputable def completionLetterEquiv (d : ℕ) :
    CompletionLetter a b z d ≃ Fin (paramCount a z + (paramCount b z + numLower n * d)) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (posIdx n).toEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

/-- The zero-based letter index, with the first group at the start. -/
noncomputable def completionLetterNumber {d : ℕ} (l : CompletionLetter a b z d) : ℕ :=
  ((completionLetterEquiv d) l).val

/-- Distinct letters have distinct indices. -/
theorem completionLetterNumber_injective (d : ℕ) :
    Function.Injective (@completionLetterNumber n a b z d) :=
  fun _ _ h => (completionLetterEquiv d).injective (Fin.ext h)

/-- Original letters keep their chart letter numbers. -/
@[simp] theorem completionLetterNumber_original {d : ℕ} (l : ChartLetter a b z) :
    completionLetterNumber (originalLetter a b z (d := d) l) = chartLetterNumber l := by
  cases l <;> rfl

/-- Fresh letters are numbered after the two parameter groups, by position and then by index. -/
@[simp] theorem completionLetterNumber_fresh {d : ℕ} (e : LowerPos n) (j : Fin d) :
    completionLetterNumber (freshLetter a b z e j) =
      paramCount a z + paramCount b z + (posIdx n e).val * d + j.val := by
  change paramCount a z + (paramCount b z + (j.val + d * (posIdx n e).val)) = _
  ac_rfl

/-- The constant term has index zero and each letter has its index plus one. -/
noncomputable def coefficientNumber {d : ℕ} : Option (CompletionLetter a b z d) → ℕ
  | none => 0
  | some l => completionLetterNumber l + 1

/-- A complete list of update, support and fresh variables, in column order. -/
def completionColumnEquiv (d : ℕ) :
    CompletionColumn a b z d ≃
      Fin ((schedule a b z).length + (Fintype.card (AllowedPos z) + d)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- The zero-based column index of a variable. -/
def completionColumnNumber {d : ℕ} (j : CompletionColumn a b z d) : ℕ :=
  ((completionColumnEquiv d) j).val

/-- Original columns keep their column numbers. -/
@[simp] theorem completionColumnNumber_original {d : ℕ} (j : RowSquareIndex a b z) :
    completionColumnNumber (originalColumn a b z (d := d) j) = columnNumber j := by
  rcases j with j | (j | j)
  · rfl
  · rfl
  · exact j.elim0

/-- Fresh columns are numbered after the steps and the allowed positions. -/
@[simp] theorem completionColumnNumber_fresh {d : ℕ} (j : Fin d) :
    completionColumnNumber (.inr (.inr j) : CompletionColumn a b z d) =
      (schedule a b z).length + Fintype.card (AllowedPos z) + j.val := by
  change (schedule a b z).length + (Fintype.card (AllowedPos z) + j.val) = _
  exact (Nat.add_assoc _ _ _).symm

/-- Column numbers of the row square are below the number of steps plus allowed positions. -/
theorem columnNumber_lt (j : RowSquareIndex a b z) :
    columnNumber j < (schedule a b z).length + Fintype.card (AllowedPos z) := by
  rcases j with j | (j | j)
  · exact j.isLt.trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left j.isLt _
  · exact j.elim0

variable (u v w : Equiv.Perm (Fin n)) {y : List Bool}
variable (hy : tripOf y = tripleCode u v w) (hn : 0 < n)
include hy hn

/-- The coded sum of the first two groups is the chart's parameter count. -/
theorem originalLetterCount_eq :
    originalLetterCount y = numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) := by
  have h0 := nPar_eq_paramCount u v w hy hn (0 : Fin 3)
  have h1 := nPar_eq_paramCount u v w hy hn (1 : Fin 3)
  change nPar y 0 = _ at h0
  change nPar y 1 = _ at h1
  rw [originalLetterCount, h0, h1, numParams]
  rfl

/-- The coded original-column count is the number of updates and support entries. -/
theorem originalColumnCount_eq :
    originalColumnCount y =
      (schedule (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)).length +
        Fintype.card (AllowedPos (Fin.revPerm * w)) := by
  rw [originalColumnCount, changeCount_eq_schedule_length u v w hy hn, nAl_of u v w hy hn]

end Counting.OrderIncidenceCode
