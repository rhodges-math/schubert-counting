module

public import SchubertCounting.Paper.CountingRankLabels
public import SchubertCounting.Paper.CountingRankLabelRootData
public import SchubertCounting.Paper.CountingRankOutputProfiles
public import Mathlib.Data.List.FinRange

/-! # The traversal profiles in the order of the nonanchor positions -/

@[expose] public section

namespace Counting.RankExample

open Finset

/-- The nonanchor positions in the numbered lower triangle. -/
def exampleNonanchors (second : Bool) : Finset (Fin 105) :=
  univ.filter (fun i => exampleAnchorIndex second i ≠ i)

/-- There are 60 nonanchor positions. -/
theorem exampleNonanchors_card (second : Bool) : (exampleNonanchors second).card = 60 := by
  rw [exampleNonanchors, ← Fintype.card_subtype]
  exact (exampleAnchorConditions second).2

private theorem sort_filter_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).sort = (List.finRange n).filter (fun i => decide (p i)) := by
  let l := (List.finRange n).filter (fun i => decide (p i))
  have hSet : l.toFinset = univ.filter p := by
    ext i
    simp [l]
  have hN : l.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hSort : (List.finRange n).Pairwise (fun i j => i ≤ j) := by
    rw [← Fin.sort_univ n]
    exact pairwise_sort _ _
  rw [← hSet]
  exact (List.toFinset_sort _ hN).2 (List.Pairwise.filter _ hSort)

private theorem filterMap_ite_some {α β : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → β) (l : List α) :
    l.filterMap (fun a => if p a then some (f a) else none) =
      (l.filter fun a => decide (p a)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

attribute [local irreducible] exampleOutputs pathProfiles exampleOutputProfile exampleAnchorIndex

/-- The displayed nonroot list is exactly the numerical nonanchor list, in
increasing position order, with the propagated profile read at each entry. -/
theorem nonrootProfiles_ordered (second : Bool) :
    nonrootProfiles ((pathProfiles second).getD #[]) =
      List.ofFn (fun k : Fin 60 => exampleOutputProfile second
        ((exampleNonanchors second).orderEmbOfFin (exampleNonanchors_card second) k)) := by
  let I := exampleNonanchors second
  let f := exampleOutputProfile second
  let T := (pathProfiles second).getD #[]
  unfold nonrootProfiles
  rw [exampleOutputs_zipIdx, List.ofFn_eq_map, List.filterMap_map]
  have h (i : Fin 105) :
      (do
        let p ← T[exampleOutputs[i.val]?.getD 0]?.join
        if p.root = i.val then none else some p) =
      if i ∈ I then some (f i) else none := by
    rw [exampleOutputProfile_lookup second i]
    have hv := exampleAnchorIndex_val (exampleAnchorConditions second) i
    by_cases hi : exampleAnchorIndex second i = i
    · have hroot : (f i).root = i.val := hv.symm.trans (congrArg Fin.val hi)
      simp [I, exampleNonanchors, hi, f, hroot]
    · have hroot : (f i).root ≠ i.val := fun he => hi (Fin.ext (hv.trans he))
      simp [I, exampleNonanchors, hi, f, hroot]
  change (List.finRange 105).filterMap (fun i => do
    let p ← T[exampleOutputs[i.val]?.getD 0]?.join
    if p.root = i.val then none else some p) = _
  rw [funext h, filterMap_ite_some]
  have hFilter : ((List.finRange 105).filter fun i => decide (i ∈ I)) = I.sort := by
    simpa only [filter_univ_mem] using (sort_filter_fin (· ∈ I)).symm
  rw [hFilter, ← listMap_orderEmbOfFin_finRange I (exampleNonanchors_card second), List.map_map,
    List.ofFn_eq_map]
  apply congrArg (fun g : Fin 60 → ExampleProfile => (List.finRange 60).map g)
  funext k
  rfl

end Counting.RankExample
