module

public import SchubertCounting.Paper.CountingOrderIncidenceRecords
public import SchubertCounting.Paper.CountingOrderIncidenceReverse
public import SchubertCounting.Paper.CountingOrderIncidenceHolder
public import SchubertCounting.Paper.CountingIncidenceCompletionEval

/-!
# Correctness of the encoded holders

The encoded source and target are the row-order numbers of the corresponding
typed positions. The reverse search then names the update or original column
that holds each coordinate.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open PrimeChart Incidence UpdSystem VecVer

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
variable (hy : tripOf y = tripleCode u v w) (hn : 0 < n)
include hy hn

local notation "a₀" => (Fin.revPerm * u)
local notation "a₁" => (Fin.revPerm * v)
local notation "z₀" => (Fin.revPerm * w)
local notation "S" => (schedule a₀ a₁ z₀)
local notation "U" => (supportUpdateSystem a₀ a₁ z₀)

private theorem scheduleRecord_get (i : Fin (S).length) :
    updateRecord (nPar y 0) ((S).get i) = candidateRecord y (changeKey y i.val) := by
  have hi : i.val < (List.range (changeCount y)).length := by
    rw [List.length_range, changeCount_eq_schedule_length u v w hy hn]
    exact i.isLt
  have h := congrArg (fun L : List (ℕ × ℕ × ℕ) => L[i.val]?) (schedule_records u v w hy hn)
  simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hi,
    List.getElem_range, Option.map_some, Option.some.injEq, List.get_eq_getElem] using h

/-- The coded source is the source coordinate of the update system. -/
theorem sourceIndex_eq (i : Fin (S).length) : sourceIndex y i.val = ((U).src i).val := by
  have h : pidx ((S).get i).source = source y (changeKey y i.val) := by
    simpa only [updateRecord, candidateRecord] using
      congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) (scheduleRecord_get u v w hy hn i)
  change sourceIndex y i.val = (posIdx n ((S).get i).source).val
  rw [sourceIndex, nOf_of u v w hy hn, ← h, posIdx_val]

/-- The coded target is the target coordinate of the update system. -/
theorem targetIndex_eq (i : Fin (S).length) : targetIndex y i.val = ((U).tgt i).val := by
  have h : pidx ((S).get i).target = target y (changeKey y i.val) := by
    simpa only [updateRecord, candidateRecord] using
      congrArg Prod.fst (scheduleRecord_get u v w hy hn i)
  change targetIndex y i.val = (posIdx n ((S).get i).target).val
  rw [targetIndex, nOf_of u v w hy hn, ← h, posIdx_val]

/-- Groups of original letters are numbered with row parameters first. -/
def chartLetterNumber {n : ℕ} {a b z : Equiv.Perm (Fin n)} : ChartLetter a b z → ℕ
  | .inl i => i.val
  | .inr j => paramCount a z + j.val

/-- The coded parameter is the original letter of the update system. -/
theorem parameter_eq_scheduleLetter (i : Fin (S).length) :
    parameter y (changeKey y i.val) = chartLetterNumber (scheduleLetter a₀ a₁ z₀ i) := by
  have h : ((S).get i).parameter.elim id (nPar y 0 + ·) = parameter y (changeKey y i.val) := by
    simpa only [updateRecord, candidateRecord] using
      congrArg (fun q : ℕ × ℕ × ℕ => q.2.2) (scheduleRecord_get u v w hy hn i)
  have h0 := nPar_eq_paramCount u v w hy hn (0 : Fin 3)
  change nPar y 0 = paramCount a₀ z₀ at h0
  rw [← h, h0]
  unfold scheduleLetter
  dsimp only
  split <;> rename_i j hj
  · change Sum.elim id (paramCount a₀ z₀ + ·) ((S).get i).parameter = j
    exact congrArg (Sum.elim id (paramCount a₀ z₀ + ·)) hj
  · change Sum.elim id (paramCount a₀ z₀ + ·) ((S).get i).parameter = paramCount a₀ z₀ + j
    exact congrArg (Sum.elim id (paramCount a₀ z₀ + ·)) hj

private theorem initialHolder_eq (e : LowerPos n) :
    (if alw y (posIdx n e) then changeCount y + alRk y (posIdx n e) + 1 else 0) =
      holderNumber ((U).ver 0 (posIdx n e)) := by
  by_cases h : (z₀).symm e.row ≤ (z₀).symm e.col
  · let f : AllowedPos z₀ := ⟨e, h⟩
    let j := (allowedNumber z₀).symm f
    have hp : (U).place j = posIdx n e := by
      change posIdx n ((allowedNumber z₀ j).val) = posIdx n e
      rw [OrderIso.apply_symm_apply]
    have hv := ((U).place_inj.isPartialInv j (posIdx n e)).2 hp
    rw [ite_eq_left ((alw_of u v w hy hn e).2 h), changeCount_eq_schedule_length u v w hy hn,
      UpdSystem.ver.eq_1, hv]
    change (S).length + alRk y (posIdx n f.val) + 1 = (S).length + j.val + 1
    rw [alRk_of u v w hy hn f]
    rfl
  · have hp : Function.partialInv (U).place (posIdx n e) = none := by
      cases he : Function.partialInv (U).place (posIdx n e) with
      | none => rfl
      | some j =>
        have hj := ((U).place_inj.isPartialInv j (posIdx n e)).1 he
        have hj' : (allowedNumber z₀ j).val = e := (posIdx n).injective hj
        exact False.elim (h (hj' ▸ (allowedNumber z₀ j).property))
    rw [ite_eq_right (mt (alw_of u v w hy hn e).1 h), UpdSystem.ver.eq_1, hp]
    rfl

/-- Each encoded holder names the same variable as the update system. -/
theorem holder_eq_ver (e : LowerPos n) {t : ℕ} (ht : t ≤ (S).length) :
    holder y t (posIdx n e) = holderNumber ((U).ver t (posIdx n e)) := by
  have ht' : t ≤ changeCount y := by rwa [changeCount_eq_schedule_length u v w hy hn]
  simpa only [holder, latestOffset, changeEnd, min_eq_left ht',
      initialHolder_eq u v w hy hn e] using
    ((U).reverseHolder_eq (targetIndex y) (targetIndex_eq u v w hy hn) (posIdx n e) ht)

end Counting.OrderIncidenceCode
