module

public import SchubertCounting.Paper.CountingOrderIncidenceBlock
public import SchubertCounting.Paper.CountingIncidenceSchedule
public import SchubertCounting.Paper.CountingRecoverIndex

/-!
# Numeric records of the incidence schedule

An update record contains the keys of its target and source positions and
the index of its original chart letter. The records are read from the
encoded triple by the same backwards chart scans as the matrix definitions.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open PrimeChart Incidence VecVer

variable {n : ℕ}

/-- The row pair and parameter index of a recorded shear. -/
def rootRecord (s : Fin n × Fin n × ℕ) : ℕ × ℕ × ℕ := (s.1.val, s.2.1.val, s.2.2)

/-- The two lower-position keys and the letter index of an update. -/
def updateRecord (dx : ℕ) (c : Change n) : ℕ × ℕ × ℕ :=
  (pidx c.target, pidx c.source, c.parameter.elim id (dx + ·))

/-- The record of a row change at a candidate column, when that coordinate exists. -/
def rowRecord (n : ℕ) (s : ℕ × ℕ × ℕ) (j : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if s.2.1 < s.1 ∧ j ≤ s.2.1 then some (s.1 * n + j, s.2.1 * n + j, s.2.2)
  else none

/-- The record of an inverse column change at a candidate row. -/
def columnRecord (n dx : ℕ) (s : ℕ × ℕ × ℕ) (i : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if s.2.1 < s.1 ∧ s.1 ≤ i then some (i * n + s.2.1, i * n + s.1, dx + s.2.2)
  else none

private theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]

/-- Encoding the lower-coordinate changes of one row shear gives its numeric records. -/
theorem rowChanges_record (dx : ℕ) (s : Fin n × Fin n × ℕ) :
    (rowChanges s).map (updateRecord dx) =
        (List.range n).filterMap (rowRecord n (rootRecord s)) := by
  rw [rowChanges, List.map_filterMap, ← finRange_val, List.filterMap_map]
  congr 1
  funext j
  by_cases h : s.2.1 < s.1 ∧ j ≤ s.2.1
  · have h' : s.2.1.val < s.1.val ∧ j.val ≤ s.2.1.val := h
    simp only [Function.comp_apply, dite_eq_left h, Option.map_some, rowRecord, rootRecord,
      ite_eq_left h', updateRecord, pidx]
    rfl
  · have h' : ¬ (s.2.1.val < s.1.val ∧ j.val ≤ s.2.1.val) := h
    simp only [Function.comp_apply, dite_eq_right h, Option.map_none, rowRecord, rootRecord,
        ite_eq_right h']
/-- Encoding the lower-coordinate changes of one inverse column shear gives its numeric records. -/
theorem columnChanges_record (dx : ℕ) (s : Fin n × Fin n × ℕ) :
    (columnChanges s).map (updateRecord dx) =
      (List.range n).filterMap (columnRecord n dx (rootRecord s)) := by
  rw [columnChanges, List.map_filterMap, ← finRange_val, List.filterMap_map]
  congr 1
  funext i
  by_cases h : s.2.1 < s.1 ∧ s.1 ≤ i
  · have h' : s.2.1.val < s.1.val ∧ s.1.val ≤ i.val := h
    simp only [Function.comp_apply, dite_eq_left h, Option.map_some, columnRecord, rootRecord,
      ite_eq_left h', updateRecord, pidx]
    rfl
  · have h' : ¬ (s.2.1.val < s.1.val ∧ s.1.val ≤ i.val) := h
    simp only [Function.comp_apply, dite_eq_right h, Option.map_none, columnRecord, rootRecord,
        ite_eq_right h']
private theorem reverse_map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).reverse = (List.range n).map (fun i => f (n - 1 - i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]

/-- The numeric root records of a chart, in reverse parameter order. -/
theorem chartSteps_record (u v w : Equiv.Perm (Fin n)) {y : List Bool}
    (hy : tripOf y = tripleCode u v w) (hn : 0 < n) (family : Fin 3) :
    (chartSteps (Fin.revPerm * ![u, v, w] family) (Fin.revPerm * w)).map rootRecord =
      (List.range (nPar y family)).map (fun i =>
        let j := nPar y family - 1 - i
        (shR y family j, shC y family j, j)) := by
  calc
    _ = ((List.range (nPar y family)).map
        (fun j => (shR y family j, shC y family j, j))).reverse := invSteps_of u v w hy hn family
    _ = _ := reverse_map_range _ _

/-- Encoding a list of row shears gives the corresponding lists of numeric row records. -/
theorem rowBatches_record (dx : ℕ) (L : List (Fin n × Fin n × ℕ)) :
    (L.flatMap rowChanges).map (updateRecord dx) =
      (L.map rootRecord).flatMap (fun s => (List.range n).filterMap (rowRecord n s)) := by
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr (fun s _ => rowChanges_record dx s)

/-- Encoding a list of inverse column shears gives the lists of numeric column records. -/
theorem columnBatches_record (dx : ℕ) (L : List (Fin n × Fin n × ℕ)) :
    (L.flatMap columnChanges).map (updateRecord dx) =
      (L.map rootRecord).flatMap (fun s => (List.range n).filterMap (columnRecord n dx s)) := by
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr (fun s _ => columnChanges_record dx s)

end Counting.OrderIncidenceCode
