module

public import SchubertCounting.Paper.CountingRankWalkTyped
public import Mathlib.Logic.Relation

/-! # Output positions and components of the two rank-fourteen walks -/

@[expose] public section

namespace Counting.RankExample

/-- The path decoder succeeds with exactly the advertised retained equations. -/
theorem walkChoices_decode (second : Bool) :
    decodeChoices exampleUpdates (pathDigits second) = some (walkChoices second) ∧
      (walkChoices second).length = 367 := by
  have hm : pathDigits second ∈ [exampleDigits, secondDigits] := by
    cases second <;> simp [pathDigits]
  have hc := List.all_eq_true.mp example_path_counts _ hm
  cases hp : decodeChoices exampleUpdates (pathDigits second) with
  | none => simp [hp] at hc
  | some choices =>
    simp only [hp, decide_eq_true_eq] at hc
    simp only [walkChoices, hp, Option.getD_some, true_and, hc.1]

private theorem exampleOutput_valid :
    exampleOutputs.all (fun v => decide (v < 412)) = true ∧ exampleOutputs.Nodup := by
  decide +kernel

/-- Each of the 105 output variables is one of the 412 vertices. -/
theorem exampleOutput_inRange (i : Fin 105) :
    exampleOutputs[i.val]?.getD 412 < 412 := by
  have hi : i.val < exampleOutputs.length := example_update_counts.2.2.2.symm ▸ i.isLt
  have h := List.all_eq_true.mp exampleOutput_valid.1 _ (List.getElem_mem hi)
  simpa only [List.getElem?_eq_getElem hi, Option.getD_some, decide_eq_true_eq] using h

/-- The traversal position of an original lower-triangle output. -/
noncomputable def exampleWalkOutput (second : Bool) (i : Fin 105) : Fin 412 :=
  (exampleWalkEquiv second).symm ⟨exampleOutputs[i.val]?.getD 412, exampleOutput_inRange i⟩

/-- Reordering an output back to original indices gives its last register. -/
theorem exampleWalkOutput_vertex (second : Bool) (i : Fin 105) :
    (exampleWalkEquiv second (exampleWalkOutput second i)).val =
    exampleOutputs[i.val]?.getD 412 := by
  simp [exampleWalkOutput]

/-- Distinct lower-triangle outputs retain distinct traversal positions. -/
theorem exampleWalkOutput_injective (second : Bool) :
    Function.Injective (exampleWalkOutput second) := by
  intro i j hij
  have hi : i.val < exampleOutputs.length := example_update_counts.2.2.2.symm ▸ i.isLt
  have hj : j.val < exampleOutputs.length := example_update_counts.2.2.2.symm ▸ j.isLt
  have h := congrArg (fun q => (exampleWalkEquiv second q).val) hij
  rw [exampleWalkOutput_vertex, exampleWalkOutput_vertex, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some] at h
  exact Fin.ext (exampleOutput_valid.2.getElem_inj_iff.mp h)

/-- The root label of every propagated profile names a genuine output. -/
theorem exampleWalkProfile_root_bound (second : Bool) (i : Fin 412) :
    (exampleWalkProfile second i).root < 105 := by
  by_contra hn
  have hNone : exampleOutputs[(exampleWalkProfile second i).root]? = none :=
    List.getElem?_eq_none_iff.mpr (example_update_counts.2.2.2.symm ▸ Nat.le_of_not_lt hn)
  have hb := (exampleWalkEquiv second (exampleWalkRoot second i)).isLt
  rw [exampleWalkRoot_vertex, walkRootVertex, List.getElem?_toArray, hNone, Option.getD_none] at hb
  exact (Nat.lt_irrefl _ hb)

/-- A walk component is exactly the traversal position of its profile's root output. -/
theorem exampleWalkRoot_eq_output (second : Bool) (i : Fin 412) :
    exampleWalkRoot second i =
      exampleWalkOutput second
        ⟨(exampleWalkProfile second i).root, exampleWalkProfile_root_bound second i⟩ := by
  apply (exampleWalkEquiv second).injective
  apply Fin.ext
  rw [exampleWalkRoot_vertex, exampleWalkOutput_vertex, walkRootVertex, List.getElem?_toArray]

/-- A profile's root position is fixed by the parent map. -/
theorem exampleWalkParent_root (second : Bool) (i : Fin 412) :
    exampleWalkParent second (exampleWalkRoot second i) = exampleWalkRoot second i := by
  apply (exampleWalkParent_fixed_iff second _).mpr
  rw [exampleWalkRoot_index]
  rfl

/-- Iterating parents reaches the root named by the profile. -/
theorem exampleWalk_related_root (second : Bool) (i : Fin 412) :
    Relation.EqvGen (fun x y => exampleWalkParent second x = y) i (exampleWalkRoot second i) := by
  induction i using (wellFounded_lt (α := Fin 412)).induction with
  | h i ih =>
    by_cases hp : exampleWalkParent second i = i
    · rw [exampleWalkRoot_fixed second i hp]
      exact .refl _
    · have h := ih (exampleWalkParent second i) (exampleWalkParent_before second i hp)
      rw [exampleWalkRoot_parent] at h
      exact .trans _ _ _ (.rel _ _ rfl) h

/-- Every retained equation is used at a typed traversal row, in one of its two orientations. -/
theorem exampleWalkEdge_covers (second : Bool) (equation : Fin 367) :
    ∃ i : Fin 412, ∃ retained, (walkChoices second)[equation.val]? = some retained ∧
      (exampleWalkStep second i = .edge equation.val retained.first retained.second ∨
       exampleWalkStep second i = .edge equation.val retained.second retained.first) := by
  have hSort : (walkEdges (pathWalk second)).insertionSort (· ≤ ·) = List.range 367 := by
    cases second
    · exact walk_edge_counts.2.2.1
    · exact walk_edge_counts.2.2.2
  have hm : equation.val ∈ walkEdges (pathWalk second) := by
    apply (List.mem_insertionSort (· ≤ ·)).mp
    rw [hSort, List.mem_range]
    exact equation.isLt
  obtain ⟨code, hCode, hRead⟩ := List.mem_filterMap.mp hm
  have hc : 105 ≤ code := by
    by_contra hn
    simp [hn] at hRead
  have he : (code - 105) / 2 = equation.val := by
    simpa only [hc, ite_true, Option.some.injEq] using hRead
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hCode
  have hBound : i < 412 := by
    rw [← pathWalk_length second]
    exact List.getElem?_eq_some_iff.mp hi |>.choose
  let j : Fin 412 := ⟨i, hBound⟩
  have hAt : walkCodeAt second j.val = code := by simp [walkCodeAt, j, hi]
  have h := exampleWalkStep_edge second j (hAt.symm ▸ hc)
  dsimp only at h
  rw [hAt, he] at h
  obtain ⟨retained, hRet, hStep⟩ := h
  refine ⟨j, retained, hRet, ?_⟩
  split at hStep
  · exact Or.inl hStep
  · exact Or.inr hStep

end Counting.RankExample
