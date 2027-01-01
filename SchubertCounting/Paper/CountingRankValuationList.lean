module

public import SchubertCounting.Paper.CountingRankValuationFast

/-! # Streaming valuation rows indexed by lists of coordinates -/

@[expose] public section

namespace Counting.RankExample.ValuationDigits

/-- Read the values at a list of coordinates in decreasing order of significance. -/
def readValuationList {α : Type*} (positions : List α) (value : α → ℤ) : ℤ :=
  (positions.foldr
    (fun pos acc => (value pos * acc.2 + acc.1, 8192 * acc.2)) ((0 : ℤ), (1 : ℤ))).1

private theorem ofFn_lookup_map {α : Type*} (positions : List α) (value : α → ℤ) :
    List.ofFn (fun j : Fin positions.length => (positions[j.val]?.map value).getD 0) =
      positions.map value := by
  induction positions with
  | nil => simp
  | cons pos positions ih =>
    simp only [List.length_cons, List.ofFn_succ, Fin.val_zero, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, Fin.val_succ, List.getElem?_cons_succ, List.map_cons, ih]

/-- A streamed reading gives the same valuation as indexing the positions separately. -/
theorem readValuationList_eq {α : Type*} {d : ℕ} (positions : List α)
    (h : positions.length = d) (value : α → ℤ) :
    readValuationList positions value =
      readValuation (fun j : Fin d => (positions[j.val]?.map value).getD 0) := by
  subst d
  rw [← readValuationFast_eq, readValuationFast, ofFn_lookup_map, List.foldr_map]
  rfl

/-- Fetch the row coordinate once, then stream the values along its column coordinates. -/
def readValuationLookup {α β : Type*} (rows : List α) (columns : List β)
    (value : α → β → ℤ) (r : ℕ) : ℤ :=
  ((rows[r]?).map fun row => readValuationList columns (value row)).getD 0

/-- The streamed lookup agrees with pointwise row and column lookups. -/
theorem readValuationLookup_eq {α β : Type*} {d : ℕ} (rows : List α) (columns : List β)
    (h : columns.length = d) (value : α → β → ℤ) (r : ℕ) :
    readValuationLookup rows columns value r =
      readValuation (fun j : Fin d =>
        match rows[r]?, columns[j.val]? with
        | some row, some column => value row column
        | _, _ => 0) := by
  cases hr : rows[r]? with
  | none => simp [readValuationLookup, hr, readValuation_zero]
  | some row =>
    simp only [readValuationLookup, hr, Option.map_some, Option.getD_some]
    rw [readValuationList_eq columns h]
    congr 1
    funext j
    cases columns[j.val]? <;> rfl

end Counting.RankExample.ValuationDigits
