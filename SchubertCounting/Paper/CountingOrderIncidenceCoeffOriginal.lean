module

public import SchubertCounting.Paper.CountingOrderIncidenceVersionBits

/-!
# The coefficients of the original columns

The coded equations have the coefficients of the incidence pencil over
characteristic two. This comparison uses the same expanded alphabet for a
row square and a completed square.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Incidence PrimeChart UpdSystem VecVer

private theorem entryCoeff_const_eq {R α : Type*} [Ring R] [DecidableEq α]
    {n m ℓ : ℕ} (U : UpdSystem n m ℓ 0) (letter : Fin m → α) (sign : Fin m → R)
    (hNeg : (-1 : R) = 1) (i : Fin m) (j : UIdx m ℓ 0) :
    entryCoeff letter sign none (U.entry (.inl i) j) =
      if j = .inl i ∨ U.ver i (U.tgt i) = some j then 1 else 0 := by
  by_cases hd : j = .inl i
  · simp [UpdSystem.entry, entryCoeff, hd]
  by_cases ht : U.ver i (U.tgt i) = some j
  · simp [UpdSystem.entry, entryCoeff, hd, ht, hNeg]
  by_cases hs : U.ver i (U.src i) = some j <;>
    simp [UpdSystem.entry, entryCoeff, hd, ht, hs]

private theorem entryCoeff_letter_eq {R α : Type*} [Ring R] [DecidableEq α]
    {n m ℓ : ℕ} (U : UpdSystem n m ℓ 0) (letter : Fin m → α) (sign : Fin m → R)
    (i : Fin m) (j : UIdx m ℓ 0) (l : α) (hSign : sign i = 1) :
    entryCoeff letter sign (some l) (U.entry (.inl i) j) =
      if U.ver i (U.src i) = some j ∧ l = letter i then 1 else 0 := by
  by_cases hs : U.ver i (U.src i) = some j
  · have hd : j ≠ .inl i := fun h => U.ver_ne_inl le_rfl (h ▸ hs)
    have ht : U.ver i (U.tgt i) ≠ some j := fun h => U.tgt_ne i (U.ver_inj h hs)
    simp [UpdSystem.entry, entryCoeff, hd, ht, hs, hSign]
  · by_cases hd : j = .inl i
    · subst j
      simp [UpdSystem.entry, entryCoeff, hs]
    · by_cases ht : U.ver i (U.tgt i) = some j <;>
        simp [UpdSystem.entry, entryCoeff, hd, ht, hs]

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
variable (hy : tripOf y = tripleCode u v w) (hn : 0 < n)
include hy hn

local notation "a₀" => (Fin.revPerm * u)
local notation "a₁" => (Fin.revPerm * v)
local notation "z₀" => (Fin.revPerm * w)
local notation "S" => (schedule a₀ a₁ z₀)
local notation "U" => (supportUpdateSystem a₀ a₁ z₀)
local notation "Idx" => (RowSquareIndex a₀ a₁ z₀)

/-- The coefficient bits in the column of an original variable, by the kind of letter. -/
theorem coefficientBit_original_iff {d : ℕ} (i e : ℕ) (j : Idx)
    (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    coefficientBit y d i (completionColumnNumber (originalColumn a₀ a₁ z₀ (d := d) j)) e
      (coefficientNumber l) ↔ match l with
    | none => constantEntry y i (columnNumber j) e
    | some l => letterEntry y i (columnNumber j) (completionLetterNumber l) := by
  have hc : columnNumber j < originalColumnCount y := by
    rw [originalColumnCount_eq u v w hy hn]
    exact columnNumber_lt j
  cases l <;> simp [coefficientBit, coefficientNumber, hc, not_le.mpr hc]

variable {R : Type*} [Ring R]

open Classical in
/-- The numerical coefficient in an original column of an update equation. -/
theorem completedPencil_update_original_coeff (hNeg : (-1 : R) = 1)
    {d : ℕ} (i : Fin (S).length) (e : ℕ) (j : Idx) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inl i) (originalColumn a₀ a₁ z₀ j) =
      if coefficientBit y d i.val (completionColumnNumber (originalColumn a₀ a₁ z₀ (d := d) j)) e
        (coefficientNumber l) then 1 else 0 := by
  classical
  have hC :
      (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inl i) (originalColumn a₀ a₁ z₀ j) =
        entryCoeff (originalLetter a₀ a₁ z₀ ∘ scheduleLetter a₀ a₁ z₀)
          (fun t => ((S).get t).equationSign) l ((U).entry (.inl i) j) := by
    rcases j with j | (j | j)
    · rfl
    · rfl
    · exact j.elim0
  rw [hC]
  cases l with
  | none =>
    rw [entryCoeff_const_eq _ _ _ hNeg]
    simp only [coefficientBit_original_iff u v w hy hn, constantEntry_update_iff u v w hy hn]
  | some l =>
    have hSign : (((S).get i).equationSign : R) = 1 := by
      unfold Change.equationSign
      cases ((S).get i).parameter
      · exact hNeg
      · rfl
    rw [entryCoeff_letter_eq _ _ _ i j l hSign]
    simp only [coefficientBit_original_iff u v w hy hn, letterEntry_update_iff u v w hy hn,
      Function.comp_apply]

open Classical in
/-- The numerical coefficient in an original column of an observation. -/
theorem completedPencil_observe_original_coeff {d i : ℕ} (hi : changeCount y ≤ i)
    (e : LowerPos n) (j : Idx) (l : Option (CompletionLetter a₀ a₁ z₀ d)) :
    (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inr e) (originalColumn a₀ a₁ z₀ j) =
      if coefficientBit y d i
          (completionColumnNumber (originalColumn a₀ a₁ z₀ (d := d) j)) (posIdx n e)
        (coefficientNumber l) then 1 else 0 := by
  classical
  have hC :
      (completedPencil a₀ a₁ z₀ d l : Matrix _ _ R) (.inr e) (originalColumn a₀ a₁ z₀ j) =
        if l = none ∧ (U).ver (S).length (posIdx n e) = some j then 1 else 0 := by
    rcases j with j | (j | j)
    · rfl
    · rfl
    · exact j.elim0
  rw [hC]
  cases l with
  | none =>
    simp only [coefficientBit_original_iff u v w hy hn, true_and,
      constantEntry_observe_iff u v w hy hn hi]
  | some l =>
    have hl : ¬ letterEntry y i (columnNumber j) (completionLetterNumber l) := by
      simp [letterEntry, not_lt.mpr hi]
    simp only [coefficientBit_original_iff u v w hy hn, reduceCtorEq, false_and, hl, ite_false]

end Counting.OrderIncidenceCode
