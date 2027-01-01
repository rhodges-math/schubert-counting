module

public import SchubertCounting.Paper.CountingOrderIncidenceNumbers

/-!
# Reading coefficients from typed update variables

An update reads the old target as a constant and the source with a letter.
An observation reads the final holder of its position.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Incidence PrimeChart UpdSystem VecVer

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
variable (hy : tripOf y = tripleCode u v w) (hn : 0 < n)
include hy hn

local notation "a₀" => (Fin.revPerm * u)
local notation "a₁" => (Fin.revPerm * v)
local notation "z₀" => (Fin.revPerm * w)
local notation "S" => (schedule a₀ a₁ z₀)
local notation "U" => (supportUpdateSystem a₀ a₁ z₀)
local notation "Idx" => (RowSquareIndex a₀ a₁ z₀)

private theorem sourceHolder_iff (i : Fin (S).length) (j : Idx) :
    columnNumber j + 1 = holder y i.val (sourceIndex y i.val) ↔
      (U).ver i.val ((U).src i) = some j := by
  rw [sourceIndex_eq u v w hy hn i]
  change columnNumber j + 1 = holder y i.val (posIdx n ((S).get i).source) ↔ _
  rw [holder_eq_ver u v w hy hn ((S).get i).source i.isLt.le]
  exact eq_comm.trans holderNumber_eq_column

private theorem targetHolder_iff (i : Fin (S).length) (j : Idx) :
    columnNumber j + 1 = holder y i.val (targetIndex y i.val) ↔
      (U).ver i.val ((U).tgt i) = some j := by
  rw [targetIndex_eq u v w hy hn i]
  change columnNumber j + 1 = holder y i.val (posIdx n ((S).get i).target) ↔ _
  rw [holder_eq_ver u v w hy hn ((S).get i).target i.isLt.le]
  exact eq_comm.trans holderNumber_eq_column

/-- A constant bit in an update row matches its diagonal or old target. -/
theorem constantEntry_update_iff (i : Fin (S).length) (j : Idx) (e : ℕ) :
    constantEntry y i.val (columnNumber j) e ↔
      j = .inl i ∨ (U).ver i.val ((U).tgt i) = some j := by
  have hi : i.val < changeCount y := by
    rw [changeCount_eq_schedule_length u v w hy hn]
    exact i.isLt
  have hCol : columnNumber j = i.val ↔ j = .inl i := by
    change columnNumber j = columnNumber (.inl i : Idx) ↔ _
    exact (columnNumber_injective _ _).eq_iff
  simp only [constantEntry, hi, hCol, true_and, not_true_eq_false, false_and, or_false,
    targetHolder_iff u v w hy hn i]

/-- A constant bit in an observation reads its final version. -/
theorem constantEntry_observe_iff {i : ℕ} (hi : changeCount y ≤ i) (e : LowerPos n) (j : Idx) :
    constantEntry y i (columnNumber j) (posIdx n e) ↔
      (U).ver (S).length (posIdx n e) = some j := by
  simp only [constantEntry, not_lt.mpr hi, false_and, false_or, not_false_eq_true, true_and]
  rw [changeCount_eq_schedule_length u v w hy hn, holder_eq_ver u v w hy hn e le_rfl]
  exact eq_comm.trans holderNumber_eq_column

/-- A letter bit picks out the source column and the update's own letter. -/
theorem letterEntry_update_iff {d : ℕ} (i : Fin (S).length) (j : Idx)
    (l : CompletionLetter a₀ a₁ z₀ d) :
    letterEntry y i.val (columnNumber j) (completionLetterNumber l) ↔
      (U).ver i.val ((U).src i) = some j ∧ l =
          originalLetter a₀ a₁ z₀ (scheduleLetter a₀ a₁ z₀ i) := by
  have hi : i.val < changeCount y := by
    rw [changeCount_eq_schedule_length u v w hy hn]
    exact i.isLt
  rw [letterEntry, and_iff_right hi, sourceHolder_iff u v w hy hn,
      parameter_eq_scheduleLetter u v w hy hn,
    ← completionLetterNumber_original (d := d), (completionLetterNumber_injective d).eq_iff]

end Counting.OrderIncidenceCode
