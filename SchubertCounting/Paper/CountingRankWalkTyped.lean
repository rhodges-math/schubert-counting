module

public import SchubertCounting.Paper.CountingRankWalkFirstTopology
public import SchubertCounting.Paper.CountingRankWalkSecondTopology

/-! # Typed vertices, parents and components of both rank-fourteen walks -/

@[expose] public section

namespace Counting.RankExample

private theorem walkTopology_true (second : Bool) : checkWalkTopologySpan second 0 412 = true := by
  cases second
  · exact first_walk_topology
  · exact second_walk_topology

private theorem walkRow_exists (second : Bool) (i : Fin 412) :
    ∃ row profile, (walkStepTable second)[i.val]?.join = some row ∧
      walkProfileAt (walkProfileTable second) row.vertex = some profile ∧
      WalkRowValid exampleOutputs.toArray (walkProfileTable second) (walkStepTable second)
        (walkPositions (walkStepTable second)) i.val row profile :=
  walkRowValid_of_span second 0 412 i.val
    (List.mem_range'.mpr ⟨i.val, i.isLt, by simp⟩) (walkTopology_true second)

/-- The oriented step assigned to a typed traversal row. -/
def exampleWalkStep (second : Bool) (i : Fin 412) : ExampleWalkStep :=
  ((walkStepTable second)[i.val]?.join).getD (.root 105 412)

/-- The propagated profile of a vertex in traversal order. -/
def exampleWalkProfile (second : Bool) (i : Fin 412) : ExampleProfile :=
  (walkProfileAt (walkProfileTable second) (exampleWalkStep second i).vertex).getD ⟨105, []⟩

/-- The decoded row exists at every one of the 412 traversal positions. -/
theorem exampleWalkStep_lookup (second : Bool) (i : Fin 412) :
    (walkStepTable second)[i.val]?.join = some (exampleWalkStep second i) := by
  obtain ⟨row, _, hr, _⟩ := walkRow_exists second i
  simp only [exampleWalkStep, hr, Option.getD_some]

/-- The traversal profile is read from the profile table at its original vertex. -/
theorem exampleWalkProfile_lookup (second : Bool) (i : Fin 412) :
    walkProfileAt (walkProfileTable second) (exampleWalkStep second i).vertex =
      some (exampleWalkProfile second i) := by
  obtain ⟨row, profile, hr, hp, _⟩ := walkRow_exists second i
  simp only [exampleWalkProfile, exampleWalkStep, hr, Option.getD_some, hp]

/-- Every traversal row passes the checks `WalkRowValid` for its parent and component. -/
theorem exampleWalkRow_valid (second : Bool) (i : Fin 412) :
    WalkRowValid exampleOutputs.toArray (walkProfileTable second) (walkStepTable second)
      (walkPositions (walkStepTable second)) i.val (exampleWalkStep second i)
        (exampleWalkProfile second i) := by
  obtain ⟨row, profile, hr, hp, hc⟩ := walkRow_exists second i
  simpa only [exampleWalkProfile, exampleWalkStep, hr, hp, Option.getD_some] using hc

/-- The original vertex underlying each traversal row. -/
def exampleWalkVertex (second : Bool) (i : Fin 412) : Fin 412 :=
  ⟨(exampleWalkStep second i).vertex, (exampleWalkRow_valid second i).1⟩

/-- The traversal position of the vertex of row `i` is `i`. -/
theorem exampleWalkVertex_position (second : Bool) (i : Fin 412) :
    walkPositionAt (walkPositions (walkStepTable second)) (exampleWalkVertex second i).val
      = i.val :=
  (exampleWalkRow_valid second i).2.1

/-- Each walk is a permutation of the 412 original update-system vertices. -/
noncomputable def exampleWalkEquiv (second : Bool) : Fin 412 ≃ Fin 412 := by
  have h : Function.Injective (exampleWalkVertex second) := by
    intro i j hij
    apply Fin.ext
    exact (exampleWalkVertex_position second i).symm.trans
      ((congrArg (fun v : Fin 412 => walkPositionAt (walkPositions (walkStepTable second)) v.val)
        hij).trans
        (exampleWalkVertex_position second j))
  exact Equiv.ofBijective (exampleWalkVertex second) ⟨h, Finite.surjective_of_injective h⟩

/-- The permutation reads the visited vertex of the exact decoded row. -/
theorem exampleWalkEquiv_vertex (second : Bool) (i : Fin 412) :
    (exampleWalkEquiv second i).val = (exampleWalkStep second i).vertex := rfl

/-- The traversal position of the supplying parent, with roots supplying themselves. -/
def exampleWalkParent (second : Bool) (i : Fin 412) : Fin 412 :=
  ⟨walkPositionAt (walkPositions (walkStepTable second)) (exampleWalkStep second i).parentVertex,
     (exampleWalkRow_valid second i).2.2.2.1⟩

/-- The traversal row named by the propagated profile's root output. -/
def exampleWalkRoot (second : Bool) (i : Fin 412) : Fin 412 :=
  ⟨walkPositionAt (walkPositions (walkStepTable second))
      (walkRootVertex exampleOutputs.toArray (exampleWalkProfile second i)),
    (exampleWalkRow_valid second i).2.2.2.2.2.2.1⟩

/-- The typed parent is the supplying endpoint of the decoded step. -/
theorem exampleWalkParent_vertex (second : Bool) (i : Fin 412) :
    (exampleWalkEquiv second (exampleWalkParent second i)).val =
      (exampleWalkStep second i).parentVertex := by
  have h := (exampleWalkRow_valid second i).2.2.2.2.1
  change ((walkStepTable second)[(exampleWalkParent second i).val]?.join).map (·.vertex) = _ at h
  rw [exampleWalkStep_lookup] at h
  exact Option.some.inj h

/-- The typed component root is the original output named by the profile. -/
theorem exampleWalkRoot_vertex (second : Bool) (i : Fin 412) :
    (exampleWalkEquiv second (exampleWalkRoot second i)).val =
      walkRootVertex exampleOutputs.toArray (exampleWalkProfile second i) := by
  have h := (exampleWalkRow_valid second i).2.2.2.2.2.2.2.1
  change ((walkStepTable second)[(exampleWalkRoot second i).val]?.join).map (·.vertex) = _ at h
  rw [exampleWalkStep_lookup] at h
  exact Option.some.inj h

/-- The named component row is a root step with exactly the profile's output index. -/
theorem exampleWalkRoot_index (second : Bool) (i : Fin 412) :
    (exampleWalkStep second (exampleWalkRoot second i)).rootIndex =
      some (exampleWalkProfile second i).root := by
  have h := (exampleWalkRow_valid second i).2.2.2.2.2.2.2.2.1
  change ((walkStepTable second)[(exampleWalkRoot second i).val]?.join).bind (·.rootIndex) = _ at h
  rw [exampleWalkStep_lookup] at h
  exact h

private theorem exampleWalk_parent_cases (second : Bool) (i : Fin 412) :
    match exampleWalkStep second i with
    | .root output _ =>
      exampleWalkParent second i = i ∧ exampleWalkRoot second i = i ∧
        (exampleWalkProfile second i).root = output
    | .edge _ parent _ =>
      exampleWalkParent second i < i ∧
        (walkProfileAt (walkProfileTable second) parent.vertex).map (·.root) =
          some (exampleWalkProfile second i).root := by
  have h := (exampleWalkRow_valid second i).2.2.2.2.2.2.2.2.2
  have hParent : (exampleWalkParent second i).val =
      walkPositionAt (walkPositions (walkStepTable second))
        (exampleWalkStep second i).parentVertex := rfl
  cases hr : exampleWalkStep second i with
  | root output vertex =>
    rw [hr] at h hParent
    exact ⟨Fin.ext (hParent.trans h.1), Fin.ext h.2.1, h.2.2⟩
  | edge equation parent child =>
    rw [hr] at h hParent
    refine ⟨?_, h.2⟩
    change (exampleWalkParent second i).val < i.val
    rw [hParent]
    exact h.1

/-- Every edge points from an earlier row, and only roots have themselves as parent. -/
theorem exampleWalkParent_before (second : Bool) (i : Fin 412) :
    exampleWalkParent second i ≠ i → exampleWalkParent second i < i := by
  have h := exampleWalk_parent_cases second i
  cases hr : exampleWalkStep second i <;> rw [hr] at h
  · exact fun hi => (hi h.1).elim
  · exact fun _ => h.1

/-- A row is fixed by the parent map precisely when its decoded step is a root. -/
theorem exampleWalkParent_fixed_iff (second : Bool) (i : Fin 412) :
    exampleWalkParent second i = i ↔ (exampleWalkStep second i).rootIndex.isSome = true := by
  have h := exampleWalk_parent_cases second i
  cases hr : exampleWalkStep second i <;> rw [hr] at h
  · simp [ExampleWalkStep.rootIndex, h.1]
  · simp [ExampleWalkStep.rootIndex, ne_of_lt h.1]

/-- At a root row the component representative is that row. -/
theorem exampleWalkRoot_fixed (second : Bool) (i : Fin 412) :
    exampleWalkParent second i = i → exampleWalkRoot second i = i := by
  have h := exampleWalk_parent_cases second i
  cases hr : exampleWalkStep second i <;> rw [hr] at h
  · exact fun _ => h.2.1
  · exact fun hi => (h.1.ne hi).elim

/-- Following a retained parent edge preserves the recovered component. -/
theorem exampleWalkRoot_parent (second : Bool) (i : Fin 412) :
    exampleWalkRoot second (exampleWalkParent second i) = exampleWalkRoot second i := by
  have h := exampleWalk_parent_cases second i
  cases hr : exampleWalkStep second i with
  | root output vertex =>
    rw [hr] at h
    rw [h.1]
  | edge equation parent child =>
    rw [hr] at h
    change exampleWalkParent second i < i ∧
      (walkProfileAt (walkProfileTable second) parent.vertex).map (·.root) =
        some (exampleWalkProfile second i).root at h
    have hv := exampleWalkParent_vertex second i
    have hp := exampleWalkProfile_lookup second (exampleWalkParent second i)
    rw [exampleWalkEquiv_vertex, hr] at hv
    change (exampleWalkStep second (exampleWalkParent second i)).vertex = parent.vertex at hv
    rw [hv] at hp
    have hProfile : (exampleWalkProfile second (exampleWalkParent second i)).root =
        (exampleWalkProfile second i).root := by
      rw [hp, Option.map_some] at h
      exact Option.some.inj h.2
    apply Fin.ext
    change walkPositionAt _
      (exampleOutputs.toArray[(exampleWalkProfile second
        (exampleWalkParent second i)).root]?.getD 412) =
      walkPositionAt _ (exampleOutputs.toArray[(exampleWalkProfile second i).root]?.getD 412)
    rw [hProfile]

/-- The traversal step is read from the given code and the retained choices. -/
theorem exampleWalkStep_decode (second : Bool) (i : Fin 412) :
    decodeWalkStep exampleOutputs.toArray (walkChoices second).toArray (walkCodeAt second i.val) =
      some (exampleWalkStep second i) := by
  have hi : i.val < (pathWalk second).length := by rw [pathWalk_length]; exact i.isLt
  have h := exampleWalkStep_lookup second i
  unfold walkStepTable at h
  rw [Array.getElem?_map, List.getElem?_toArray, List.getElem?_eq_getElem hi, Option.map_some] at h
  simpa only [walkCodeAt, List.getElem?_eq_getElem hi, Option.getD_some, Option.join_some] using h

/-- A root step uses exactly the numbered original output. -/
theorem exampleWalkStep_root (second : Bool) (i : Fin 412) (hc : walkCodeAt second i.val < 105) :
    ∃ v, exampleOutputs[walkCodeAt second i.val]? = some v ∧
      exampleWalkStep second i = .root (walkCodeAt second i.val) v := by
  have h := exampleWalkStep_decode second i
  rw [decodeWalkStep, ite_eq_left hc, List.getElem?_toArray] at h
  obtain ⟨v, hv, hStep⟩ := Option.map_eq_some_iff.mp h
  exact ⟨v, hv, hStep.symm⟩

/-- A nonroot step uses exactly its retained equation, oriented by the parity of the code. -/
theorem exampleWalkStep_edge (second : Bool) (i : Fin 412) (hc : 105 ≤ walkCodeAt second i.val) :
    let code := walkCodeAt second i.val
    let equation := (code - 105) / 2
    ∃ retained, (walkChoices second)[equation]? = some retained ∧
      exampleWalkStep second i =
        if (code - 105) % 2 = 0 then .edge equation retained.first retained.second
        else .edge equation retained.second retained.first := by
  intro code equation
  have h := exampleWalkStep_decode second i
  change decodeWalkStep exampleOutputs.toArray (walkChoices second).toArray code =
    some (exampleWalkStep second i) at h
  rw [decodeWalkStep, ite_eq_right (not_lt.mpr hc)] at h
  dsimp only at h
  rw [List.getElem?_toArray] at h
  obtain ⟨retained, hRetained, hStep⟩ := Option.map_eq_some_iff.mp h
  exact ⟨retained, hRetained, hStep.symm⟩

end Counting.RankExample
