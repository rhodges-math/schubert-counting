module

public import SchubertCounting.Paper.CountingOrderIncidenceNumbers

/-!
# The fresh columns in the encoded incidence pencil

There are no fresh terms in the update rows. Each fresh term occurs in the
single observation entry assigned to its letter.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Incidence PrimeChart VecVer

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
variable (hy : tripOf y = tripleCode u v w) (hn : 0 < n)
include hy hn

local notation "a₀" => (Fin.revPerm * u)
local notation "a₁" => (Fin.revPerm * v)
local notation "z₀" => (Fin.revPerm * w)
local notation "S" => (schedule a₀ a₁ z₀)

private theorem freshColumn_of {d : ℕ} (j : Fin d) :
    completionColumnNumber (.inr (.inr j) : CompletionColumn a₀ a₁ z₀ d) =
      originalColumnCount y + j.val := by
  rw [completionColumnNumber_fresh, originalColumnCount_eq u v w hy hn]

/-- Encoding a fresh observation coefficient checks exactly its designated letter. -/
theorem coefficientBit_observe_fresh_iff {d i : ℕ} (hi : changeCount y ≤ i)
    (e : LowerPos n) (j : Fin d) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    coefficientBit y d i (completionColumnNumber (.inr (.inr j) : CompletionColumn a₀ a₁ z₀ d))
      (posIdx n e) (coefficientNumber l) ↔ l = some (freshLetter a₀ a₁ z₀ e j) := by
  rw [freshColumn_of u v w hy hn j]
  have hCol : originalColumnCount y ≤ originalColumnCount y + j.val := Nat.le_add_right _ _
  have hBound := Nat.add_lt_add_left j.isLt (originalColumnCount y)
  simp only [coefficientBit, not_lt.mpr hCol, false_and, false_or, hCol, hBound, hi,
    true_and, Nat.add_sub_cancel_left]
  cases l with
  | none => simp [coefficientNumber]
  | some l =>
    rw [coefficientNumber, originalLetterCount_eq u v w hy hn, numParams,
      ← completionLetterNumber_fresh (a := a₀) (b := a₁) (z := z₀) e j, Nat.add_right_cancel_iff,
      (completionLetterNumber_injective d).eq_iff, Option.some.injEq]

variable {R : Type*} [Ring R]

open Classical in
/-- In an update row the coded fresh coefficient is zero, as in the pencil. -/
theorem completedPencil_update_fresh_coeff {d : ℕ} (i : Fin (S).length) (e : ℕ)
    (j : Fin d) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inl i) (.inr (.inr j)) =
      if coefficientBit y d i.val
        (completionColumnNumber (.inr (.inr j) : CompletionColumn a₀ a₁ z₀ d)) e
        (coefficientNumber l) then 1 else 0 := by
  classical
  have hi : i.val < changeCount y := by
    rw [changeCount_eq_schedule_length u v w hy hn]
    exact i.isLt
  have hCol : originalColumnCount y ≤ originalColumnCount y + j.val := Nat.le_add_right _ _
  simp only [completedPencil_update_fresh, freshColumn_of u v w hy hn j, coefficientBit,
    not_lt.mpr hCol, not_le.mpr hi, false_and, and_false, or_false, ite_false]

open Classical in
/-- In an observation row the coded fresh coefficient agrees with the pencil. -/
theorem completedPencil_observe_fresh_coeff {d i : ℕ} (hi : changeCount y ≤ i) (e : LowerPos n)
    (j : Fin d) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inr e) (.inr (.inr j)) =
      if coefficientBit y d i
        (completionColumnNumber (.inr (.inr j) : CompletionColumn a₀ a₁ z₀ d)) (posIdx n e)
        (coefficientNumber l) then 1 else 0 := by
  classical
  change (if l = some (freshLetter a₀ a₁ z₀ e j) then (1 : R) else 0) = _
  simp only [coefficientBit_observe_fresh_iff u v w hy hn hi]

end Counting.OrderIncidenceCode
