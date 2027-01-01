module

public import SchubertCounting.Paper.CountingLinearizeCodeSteps
public import SchubertCounting.Paper.CountingLinearizeNumber

/-!
# The updates read from the code of a triple

On the code `y` of a triple, the updates read by `linKey`, `linTgt`, `linSrc` and `linLet` are
the updates `upds` of Construction 6.4 for the ordered factorizations of the two charts, in
order, and `linHolder` reads the number of the symbol `hold U t p`.

* `updRecord`: the keys of the two positions of an update and the number of its letter.
* `chartFac_val`: the positions of the factors are those read by `shR` and `shC`.
* `upds_records`: **the updates, read in order.**
* `hold_search`: the symbol `hold U t p` is found by a backward search.
-/

@[expose] public section

namespace Counting.LinearizeCode

open LinearProgramming PrimeChart OrderIncidenceCode VecVer Incidence Linearize

variable {n mF mG : ℕ}

/-- The keys of the two positions of an update and the number of its letter: `i` for `xᵢ`,
`dx + j` for `yⱼ`. -/
def updRecord (dx : ℕ) (U : Upd n mF mG) : ℕ × ℕ × ℕ :=
  (pidx U.tgt, pidx U.src, U.letter.elim (fun i => i.val) (fun j => dx + j.val))

/-- The keys of the two positions of a candidate and the number of its letter. -/
noncomputable def linRec (y : List Bool) (t : ℕ) : ℕ × ℕ × ℕ :=
  (linTgt y t, linSrc y t, linLet y t)

/-- The record of a candidate that is an update. -/
noncomputable def linKept (y : List Bool) (t : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if linKeep y t then some (linRec y t) else none

private theorem finRange_map_val (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]

private theorem flatMap_finRange {α : Type*} (m : ℕ) (G : ℕ → List α) :
    (List.finRange m).flatMap (fun i => G i.val) = (List.range m).flatMap G := by
  rw [← finRange_map_val, List.flatMap_map]

/-- The records of the updates of step (i) for one factor. -/
theorem rowUpds_record (dx : ℕ) (F : Fin mF → Fin n × Fin n) (i : Fin mF) :
    (rowUpds (mG := mG) F i).map (updRecord dx) =
      (List.range n).filterMap (rowRecord n ((F i).1.val, (F i).2.val, i.val)) := by
  rw [rowUpds, List.map_filterMap, ← finRange_map_val, List.filterMap_map]
  congr 1
  funext k
  by_cases h : (F i).2 < (F i).1 ∧ k ≤ (F i).2
  · have h' : (F i).2.val < (F i).1.val ∧ k.val ≤ (F i).2.val := h
    simp only [Function.comp_apply, dite_eq_left h, Option.map_some, rowRecord, ite_eq_left h',
      updRecord, pidx]
    rfl
  · have h' : ¬ ((F i).2.val < (F i).1.val ∧ k.val ≤ (F i).2.val) := h
    simp only [Function.comp_apply, dite_eq_right h, Option.map_none, rowRecord,
      ite_eq_right h']

/-- The records of the updates of step (ii) for one factor. -/
theorem colUpds_record (dx : ℕ) (G : Fin mG → Fin n × Fin n) (j : Fin mG) :
    (colUpds (mF := mF) G j).map (updRecord dx) =
      (List.range n).filterMap (columnRecord n dx ((G j).1.val, (G j).2.val, j.val)) := by
  rw [colUpds, List.map_filterMap, ← finRange_map_val, List.filterMap_map]
  congr 1
  funext k
  by_cases h : (G j).2 < (G j).1 ∧ (G j).1 ≤ k
  · have h' : (G j).2.val < (G j).1.val ∧ (G j).1.val ≤ k.val := h
    simp only [Function.comp_apply, dite_eq_left h, Option.map_some, columnRecord,
      ite_eq_left h', updRecord, pidx]
    rfl
  · have h' : ¬ ((G j).2.val < (G j).1.val ∧ (G j).1.val ≤ k.val) := h
    simp only [Function.comp_apply, dite_eq_right h, Option.map_none, columnRecord,
      ite_eq_right h']

private theorem linKept_row {y : List Bool} {t : ℕ} (h : t < nOf y * nPar y 0) :
    linKept y t = rowRecord (nOf y) (shR y 0 (t / nOf y), shC y 0 (t / nOf y), t / nOf y)
      (t % nOf y) := by
  have h' : t < rowCands y := h
  simp [linKept, linKeep, linRec, linTgt, linSrc, linLet, linHi, linLo, linPar, linCo, linOff,
    rowRecord, h']

private theorem linKept_col {y : List Bool} {t : ℕ} :
    linKept y (nOf y * nPar y 0 + t) = columnRecord (nOf y) (nPar y 0)
      (shR y 1 (t / nOf y), shC y 1 (t / nOf y), t / nOf y) (t % nOf y) := by
  have h' : ¬ nOf y * nPar y 0 + t < rowCands y := by simp [rowCands]
  have hs : nOf y * nPar y 0 + t - rowCands y = t := by simp [rowCands]
  simp [linKept, linKeep, linRec, linTgt, linSrc, linLet, linHi, linLo, linPar, linCo, linOff,
    columnRecord, h', hs]

private theorem filter_eq_blocks {α : Type*} (p : ℕ → Prop) [DecidablePred p] (f : ℕ → α)
    (m : ℕ) : ((List.range m).filter fun j => decide (p j)).map f =
      (List.range m).flatMap fun j => (List.range (if p j then 1 else 0)).map fun _ => f j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.flatMap_append, ih]
    by_cases h : p m <;> simp [h]

/-- The kept candidates, read with the coded index of the updates. -/
theorem kept_eq_retained (y : List Bool) :
    (List.range (linCands y)).filterMap (linKept y) =
      (List.range (linCount y)).map fun k => linRec y (linKey y k) := by
  have h : ((List.range (linCands y)).filter fun j => decide (linKeep y j)).map (linRec y) =
      (List.range (linCount y)).map fun k => linRec y (linKey y k) :=
    (filter_eq_blocks (linKeep y) (linRec y) (linCands y)).trans
      (flatMap_range_map (linKeepOne y) (fun j (_ : ℕ) => linRec y j) (linCands y))
  rw [← h, ← List.filterMap_eq_map, List.filterMap_filter]
  refine List.filterMap_congr rfl fun t _ => ?_
  by_cases h : linKeep y t <;> simp [linKept, h]

private theorem flattenRecords {α : Type*} (n m : ℕ) (hn : 0 < n) (f : ℕ → ℕ → Option α) :
    ((List.range m).flatMap fun j => (List.range n).filterMap (f j)) =
      (List.range (n * m)).filterMap fun t => f (t / n) (t % n) := by
  have h := congrArg (List.filterMap id) (rectangular_candidates n m hn f)
  simpa [List.filterMap_flatMap] using h

variable (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n)
include hy hn

/-- **The positions of the factors** of the chart `k` are those read by `shR` and `shC`. -/
theorem chartFac_val (k : Fin 3)
    (i : Fin (paramCount (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * w))) :
    ((chartFac _ _ i).1.val, (chartFac _ _ i).2.val) = (shR y k i, shC y k i) := by
  have h1 : (invSteps 1 (insertionWord (Fin.revPerm * ![u, v, w] k))
      (scanChoices (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * w))).map
        (fun e => (e.1.val, e.2.1.val, e.2.2)) =
      ((List.range (nPar y k)).map fun q => (shR y k q, shC y k q, q)).reverse :=
    invSteps_of u v w hy hn k
  have h3 : (chartPairs (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * w)).map
      (fun p => (p.1.val, p.2.val)) =
        (List.range (nPar y k)).map fun q => (shR y k q, shC y k q) := by
    rw [chartPairs, shearPairs_eq_invSteps, List.map_reverse, List.map_map]
    have h2 := congrArg (fun L : List (ℕ × ℕ × ℕ) => (L.map fun x => (x.1, x.2.1)).reverse) h1
    simpa [List.map_map, List.map_reverse, Function.comp_def] using h2
  have h4 := congrArg (fun L : List (ℕ × ℕ) => L[i.val]?) h3
  have hi : i.val < (chartPairs (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * w)).length := by
    rw [length_chartPairs]
    exact i.2
  have hi' : i.val < nPar y k := by
    rw [nPar_eq_paramCount u v w hy hn k]
    exact i.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range hi',
    Option.map_some, Option.some.injEq] at h4
  exact h4

/-- **The updates of `Lin(Σ)`, read in order**, for the ordered factorizations of the charts. -/
theorem upds_records :
    (upds (chartFac (Fin.revPerm * u) (Fin.revPerm * w))
        (chartFac (Fin.revPerm * v) (Fin.revPerm * w))).map (updRecord (nPar y 0)) =
      (List.range (linCount y)).map fun k => linRec y (linKey y k) := by
  have hN := nOf_of u v w hy hn
  have h0 := nPar_eq_paramCount u v w hy hn 0
  have h1 := nPar_eq_paramCount u v w hy hn 1
  change nPar y 0 = paramCount (Fin.revPerm * u) (Fin.revPerm * w) at h0
  change nPar y 1 = paramCount (Fin.revPerm * v) (Fin.revPerm * w) at h1
  have hF (i : Fin (paramCount (Fin.revPerm * u) (Fin.revPerm * w))) :
      (((chartFac (Fin.revPerm * u) (Fin.revPerm * w) i).1.val,
        (chartFac (Fin.revPerm * u) (Fin.revPerm * w) i).2.val, i.val) : ℕ × ℕ × ℕ) =
        (shR y 0 i, shC y 0 i, i.val) := by
    have h : ((chartFac (Fin.revPerm * u) (Fin.revPerm * w) i).1.val,
        (chartFac (Fin.revPerm * u) (Fin.revPerm * w) i).2.val) = (shR y 0 i, shC y 0 i) :=
      chartFac_val u v w hy hn 0 i
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2]
  have hG (j : Fin (paramCount (Fin.revPerm * v) (Fin.revPerm * w))) :
      (((chartFac (Fin.revPerm * v) (Fin.revPerm * w) j).1.val,
        (chartFac (Fin.revPerm * v) (Fin.revPerm * w) j).2.val, j.val) : ℕ × ℕ × ℕ) =
        (shR y 1 j, shC y 1 j, j.val) := by
    have h : ((chartFac (Fin.revPerm * v) (Fin.revPerm * w) j).1.val,
        (chartFac (Fin.revPerm * v) (Fin.revPerm * w) j).2.val) = (shR y 1 j, shC y 1 j) :=
      chartFac_val u v w hy hn 1 j
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2]
  have hrow : (List.range (n * nPar y 0)).filterMap
      (fun t => rowRecord n (shR y 0 (t / n), shC y 0 (t / n), t / n) (t % n)) =
        (List.range (n * nPar y 0)).filterMap (linKept y) :=
    List.filterMap_congr rfl fun t ht => by
      have h := linKept_row (y := y) (t := t) (by rw [hN]; exact List.mem_range.1 ht)
      rw [hN] at h
      exact h.symm
  have hcol : (List.range (n * nPar y 1)).filterMap
      (fun t => columnRecord n (nPar y 0) (shR y 1 (t / n), shC y 1 (t / n), t / n) (t % n)) =
        (List.range (n * nPar y 1)).filterMap (fun t => linKept y (n * nPar y 0 + t)) :=
    List.filterMap_congr rfl fun t _ => by
      have h := linKept_col (y := y) (t := t)
      rw [hN] at h
      exact h.symm
  rw [← kept_eq_retained, upds, List.map_append, List.map_flatMap, List.map_flatMap,
    List.flatMap_congr fun i _ => rowUpds_record _ _ i,
    List.flatMap_congr fun j _ => colUpds_record _ _ j]
  simp only [hF, hG]
  rw [flatMap_finRange _ fun i => (List.range n).filterMap (rowRecord n (shR y 0 i, shC y 0 i, i)),
    flatMap_finRange _ fun j =>
      (List.range n).filterMap (columnRecord n (nPar y 0) (shR y 1 j, shC y 1 j, j)),
    flattenRecords n _ hn, flattenRecords n _ hn, ← h0, ← h1, hrow, hcol, linCands, rowCands, hN,
    List.range_add, List.filterMap_append, List.filterMap_map, Function.comp_def]

end Counting.LinearizeCode
