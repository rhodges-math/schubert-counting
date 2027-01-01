module

public import SchubertCounting.Paper.CountingOrderIncidenceCoeffOriginal
public import SchubertCounting.Paper.CountingOrderIncidenceCoeffFresh

/-!
# Exact coefficient tables for the two price queries

Update rows use their schedule indices. Observation rows follow them, in the
order specified by the query. The same numerical coefficients represent
both query pencils.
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
local notation "M" => (Fintype.card (AllowedPos z₀))

variable {R : Type*} [Ring R] {d : ℕ}

open Classical in
private theorem completed_update_coeff (hNeg : (-1 : R) = 1)
    (i : Fin (S).length) (e : ℕ) (j : CompletionColumn a₀ a₁ z₀ d)
    (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inl i) j =
      if coefficientBit y d i.val (completionColumnNumber j) e
          (coefficientNumber l) then 1 else 0 := by
  rcases j with t | (s | j)
  · exact completedPencil_update_original_coeff u v w hy hn hNeg i e (.inl t) l
  · exact completedPencil_update_original_coeff u v w hy hn hNeg i e (.inr (.inl s)) l
  · exact completedPencil_update_fresh_coeff u v w hy hn i e j l

open Classical in
private theorem completed_observe_coeff {i : ℕ} (hi : changeCount y ≤ i) (e : LowerPos n)
    (j : CompletionColumn a₀ a₁ z₀ d) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inr e) j =
      if coefficientBit y d i (completionColumnNumber j) (posIdx n e)
          (coefficientNumber l) then 1 else 0 := by
  rcases j with t | (s | j)
  · exact completedPencil_observe_original_coeff u v w hy hn hi e (.inl t) l
  · exact completedPencil_observe_original_coeff u v w hy hn hi e (.inr (.inl s)) l
  · exact completedPencil_observe_fresh_coeff u v w hy hn hi e j l

open Classical in
/-- A row query has the same coefficients restricted to the chosen observation
rows and original columns, using the full two-group alphabet. -/
theorem rowCoefficient_eq (hNeg : (-1 : R) = 1) (obs : Fin M → LowerPos n)
    (read : ℕ → ℕ) (hRead : ∀ p, read p.val = (posIdx n (obs p)).val)
    (i j : RowSquareIndex a₀ a₁ z₀) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    let k := columnNumber i
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R)
      (Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ obs) Fin.elim0) i) (originalColumn a₀ a₁ z₀ j) =
      if coefficientBit y d k (columnNumber j) (read (k - changeCount y))
        (coefficientNumber l) then 1 else 0 := by
  rcases i with t | (p | p)
  · have h := completedPencil_update_original_coeff u v w hy hn hNeg
      t (read (t.val - changeCount y)) j l
    refine h.trans (if_congr ?_ rfl rfl)
    change coefficientBit y d t.val (completionColumnNumber (originalColumn a₀ a₁ z₀ (d := d) j))
      (read (t.val - changeCount y)) (coefficientNumber l) ↔
        coefficientBit y d t.val (columnNumber j) (read (t.val - changeCount y))
            (coefficientNumber l)
    rw [completionColumnNumber_original]
  · let k := (S).length + p.val
    have hi : changeCount y ≤ k := by
      rw [changeCount_eq_schedule_length u v w hy hn]
      exact Nat.le_add_right _ _
    have hObs : read (k - changeCount y) = (posIdx n (obs p)).val := by
      rw [changeCount_eq_schedule_length u v w hy hn]
      change read ((S).length + p.val - (S).length) = _
      rw [Nat.add_sub_cancel_left, hRead p]
    change (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inr (obs p))
        (originalColumn a₀ a₁ z₀ j) =
      if coefficientBit y d k (columnNumber j) (read (k - changeCount y))
        (coefficientNumber l) then 1 else 0
    simpa only [hObs, completionColumnNumber_original] using
      completedPencil_observe_original_coeff u v w hy hn hi (obs p) j l
  · exact p.elim0

end Counting.OrderIncidenceCode
