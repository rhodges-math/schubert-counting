module

public import SchubertCounting.Paper.CountingOrderIncidenceSerial

/-!
# Agreement of coded and typed incidence updates

The coded enumeration deletes the same invalid candidates as the typed
schedule, and keeps the target, source and parameter of each update that occurs.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open PrimeChart Incidence

/-- The target, source and parameter of a candidate, before filtering. -/
noncomputable def candidateRecord (y : List Bool) (t : ℕ) : ℕ × ℕ × ℕ :=
  (target y t, source y t, parameter y t)

private noncomputable def keptRecord (y : List Bool) (t : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if keep y t then some (candidateRecord y t) else none

private theorem columnRecord_eq {y : List Bool} {t : ℕ} (h : t < columnCount y) :
    keptRecord y t = columnRecord (nOf y) (nPar y 0)
      (shR y 1 (reverseParameter y 1 t), shC y 1 (reverseParameter y 1 t),
        reverseParameter y 1 t) (coordinate y t) := by
  have ht : t < candidateCount y := h.trans_le (Nat.le_add_right _ _)
  simp [keptRecord, keep, candidateRecord, columnRecord, parent, child, target, source,
      parameter, h, ht]

private theorem rowRecord_eq {y : List Bool} {t : ℕ} (h : t < nOf y * nPar y 0) :
    keptRecord y (columnCount y + t) = rowRecord (nOf y)
      (shR y 0 (reverseParameter y 0 t), shC y 0 (reverseParameter y 0 t),
        reverseParameter y 0 t) (coordinate y t) := by
  let j := columnCount y + t
  have hpass : ¬ j < columnCount y := by omega
  have ht : j < candidateCount y := Nat.add_lt_add_left h _
  have hsub : j - columnCount y = t := by omega
  have hcoord : coordinate y j = coordinate y t := by
    simp only [coordinate, j, columnCount, Nat.mul_add_mod_self_left]
  change keptRecord y j = _
  simp [keptRecord, keep, candidateRecord, rowRecord, parent, child, target, source, parameter,
    hpass, ht, hsub, hcoord]

private theorem flattenRecords {α : Type*} (n m : ℕ) (hn : 0 < n)
    (f : ℕ → ℕ → Option α) :
    ((List.range m).flatMap fun j => (List.range n).filterMap (f j)) =
      (List.range (n * m)).filterMap fun t => f (t / n) (t % n) := by
  have h := congrArg (List.filterMap id) (rectangular_candidates n m hn f)
  simpa [List.filterMap_flatMap] using h

private theorem records_eq_retained (y : List Bool) :
    (List.range (candidateCount y)).filterMap (keptRecord y) =
      (List.range (changeCount y)).map (fun i => candidateRecord y (changeKey y i)) := by
  rw [← retained_candidates y, ← List.filterMap_eq_map, List.filterMap_filter]
  apply List.filterMap_congr rfl
  intro t _
  by_cases h : keep y t <;> simp [keptRecord, h]

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
variable (hy : tripOf y = tripleCode u v w) (hn : 0 < n)
include hy hn

/-- The encoded chart and the typed chart have the same parameter count. -/
theorem nPar_eq_paramCount (family : Fin 3) :
    nPar y family = paramCount (Fin.revPerm * ![u, v, w] family) (Fin.revPerm * w) := by
  simpa [chartSteps_length] using
    (congrArg List.length (chartSteps_record u v w hy hn family)).symm

/-- Encoding the typed schedule gives precisely the retained candidates, in order. -/
theorem schedule_records :
    (schedule (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)).map
      (updateRecord (nPar y 0)) =
        (List.range (changeCount y)).map (fun i => candidateRecord y (changeKey y i)) := by
  have h0 := chartSteps_record u v w hy hn (0 : Fin 3)
  have h1 := chartSteps_record u v w hy hn (1 : Fin 3)
  change (chartSteps (Fin.revPerm * u) (Fin.revPerm * w)).map rootRecord = _ at h0
  change (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).map rootRecord = _ at h1
  have hN := nOf_of u v w hy hn
  rw [schedule, List.map_append, columnBatches_record, rowBatches_record, h0, h1,
    ← records_eq_retained y]
  have hz : (0 : Fin 3).val = 0 := rfl
  have ho : (1 : Fin 3).val = 1 := rfl
  simp only [List.flatMap_map, hz, ho, flattenRecords n _ hn]
  have hc : n * nPar y 1 = columnCount y := by rw [columnCount, hN]
  have hr : n * nPar y 0 = nOf y * nPar y 0 := by rw [hN]
  rw [hc, hr, candidateCount, List.range_add, List.filterMap_append, List.filterMap_map]
  apply congrArg₂ List.append
  · apply List.filterMap_congr rfl
    intro t ht
    have h := columnRecord_eq (List.mem_range.mp ht)
    simpa only [coordinate, reverseParameter, hN] using h.symm
  · apply List.filterMap_congr rfl
    intro t ht
    have h := rowRecord_eq (List.mem_range.mp ht)
    simpa only [Function.comp_apply, coordinate, reverseParameter, hN] using h.symm

/-- The coded length counts the updates of the incidence system. -/
theorem changeCount_eq_schedule_length :
    changeCount y = (schedule (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)).length := by
  simpa using (congrArg List.length (schedule_records u v w hy hn)).symm

end Counting.OrderIncidenceCode
