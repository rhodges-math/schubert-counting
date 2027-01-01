module

public import SchubertCounting.Paper.CountingRankValuations
public import SchubertCounting.Paper.CountingRankLabelCodes
public import Mathlib.Data.List.Sort

/-! # The exact coordinate order of the appendix's valuation rows -/

@[expose] public section

namespace Counting.RankExample.PathValuation

private def rowCoords : List (LowerPos 14) :=
  (List.finRange 14).flatMap fun i =>
    (List.finRange 14).filterMap fun j => if h : j ≤ i then some (LowerPos.mk i j h) else none

private def digitCoords : List (WeightCoord 14) :=
  let L := List.finRange 14
  (L.flatMap fun j => L.reverse.filterMap fun i =>
    if h : j < i then some (LowerPos.mk i j h.le) else none) ++
      L.map (fun i => LowerPos.mk i i le_rfl)

private theorem rowCoords_length : rowCoords.length = 105 := by decide +kernel

private theorem digitCoords_length : digitCoords.length = 105 := by decide +kernel

private theorem rowCoords_chain : rowCoords.IsChain (· < ·) := by decide +kernel

private theorem digitCoords_chain : digitCoords.IsChain (· < ·) := by decide +kernel

private theorem rowCoords_map :
    rowCoords.map (fun e : LowerPos 14 => (e.row, e.col)) = examplePositions := by decide +kernel

private theorem digitCoords_map :
    digitCoords.map (fun e : WeightCoord 14 => (LowerPos.row e, LowerPos.col e)) =
      mongePositions := by
  decide +kernel

private theorem get_eq_sorted_iso {α : Type*} [LinearOrder α] [Finite α]
    (L : List α) (hL : L.IsChain (· < ·)) (I : Fin L.length ≃o α) (i : Fin L.length) :
    L.get i = I i := by
  have hPair := List.isChain_iff_pairwise.mp hL
  have hMono : StrictMono L.get := (List.sortedLT_iff_pairwise.mpr hPair).strictMono_get
  have hInj : Function.Injective (I.symm ∘ L.get) := I.symm.injective.comp hMono.injective
  have hSurj (x : α) : ∃ i, L.get i = x := by
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hInj (I.symm x)
    exact ⟨j, I.symm.injective hj⟩
  let E := hMono.orderIsoOfSurjective L.get hSurj
  exact congrFun (congrArg (fun e : Fin L.length ≃o α => (e : Fin L.length → α))
    (Subsingleton.elim E I)) i

/-- The row-major position table gives the same order as the chart coordinates. -/
theorem examplePositions_get (i : Fin 105) :
    examplePositions[i.val]? = some ((examplePosition i).row, (examplePosition i).col) := by
  let j := i.cast rowCoords_length.symm
  let E := (Fin.castOrderIso rowCoords_length).trans examplePosition
  have h := get_eq_sorted_iso rowCoords rowCoords_chain E j
  change rowCoords[j.val] = examplePosition (j.cast rowCoords_length) at h
  simp only [j, Fin.cast_cast, Fin.cast_eq_self] at h
  have hi : i.val < rowCoords.length := rowCoords_length.symm ▸ i.isLt
  have h' : rowCoords[i.val] = examplePosition i := by simpa only [Fin.val_cast] using h
  rw [← rowCoords_map, List.getElem?_map, List.getElem?_eq_getElem hi, h', Option.map_some]

/-- The column-ordered digit table gives the same order as the Monge basis. -/
theorem mongePositions_get (i : Digit) :
    mongePositions[i.val]? = some (LowerPos.row (coordIso 14 (i.cast example_numLower.symm)),
        LowerPos.col (coordIso 14 (i.cast example_numLower.symm))) := by
  let j := i.cast digitCoords_length.symm
  let E := (Fin.castOrderIso (digitCoords_length.trans example_numLower.symm)).trans (coordIso 14)
  have h := get_eq_sorted_iso digitCoords digitCoords_chain E j
  change digitCoords[j.val] = coordIso 14 (j.cast (digitCoords_length.trans example_numLower.symm))
    at h
  simp only [j, Fin.cast_cast] at h
  have hi : i.val < digitCoords.length := digitCoords_length.symm ▸ i.isLt
  have h' : digitCoords[i.val] = coordIso 14 (i.cast example_numLower.symm) := by
    simpa only [Fin.val_cast] using h
  rw [← digitCoords_map, List.getElem?_map, List.getElem?_eq_getElem hi, h', Option.map_some]

/-- The computed integral Monge digit equals the corresponding entry in the
manuscript's standard weight. -/
theorem mongeRow_eq_stdWeight (i : Fin 105) (j : Digit) :
    (mongeRow i j : ℚ) = stdWeight (examplePosition i) (j.cast example_numLower.symm) := by
  let e := examplePosition i
  let c : LowerPos 14 := coordIso 14 (j.cast example_numLower.symm)
  simp only [mongeRow, examplePositions_get, mongePositions_get, stdWeight, colInd]
  change (Int.cast (if e.col = c.col ∧ e.col ≤ c.row ∧ c.row ≤ e.row then 1 else 0) : ℚ) =
    if c.col.val = e.col.val ∧ c.row.val ≤ e.row.val then 1 else 0
  have heq : e.col = c.col ∧ e.col ≤ c.row ∧ c.row ≤ e.row ↔
      c.col.val = e.col.val ∧ c.row.val ≤ e.row.val := by
    constructor
    · intro h
      exact ⟨congrArg Fin.val h.1.symm, h.2.2⟩
    · intro h
      have he : e.col = c.col := Fin.ext h.1.symm
      exact ⟨he, he.symm ▸ c.col_le_row, h.2⟩
  by_cases h : c.col.val = e.col.val ∧ c.row.val ≤ e.row.val
  · simp only [ite_eq_left (heq.2 h), ite_eq_left h, Int.cast_one]
  · simp only [ite_eq_right (fun hp => h (heq.1 hp)), ite_eq_right h, Int.cast_zero]

end Counting.RankExample.PathValuation
