module

public import SchubertCounting.GroupActions.Varieties.MixedCoordinates
public import SchubertCounting.SchubertGeometry.Deodhar.Parameters

/-! # Products of Deodhar parameter coordinates

The omitted coordinates form a split torus and the decreasing coordinates form affine space.
Their product is isomorphic to the open parameter variety, with the expected coordinate counts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupActions CartesianMonoidalCategory MonoidalCategory
open BruhatIntervals
noncomputable section
namespace SchubertGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K) {word : List G.rootBase.support}
  (expression : Subexpression word)

/-- The omitted positions inside the selected parameter coordinates. -/
def deodharEqualPositions : Finset (deodharIndex G expression) := by
  classical
  letI : Fintype (deodharIndex G expression) := Fintype.ofFinite _
  exact Finset.univ.filter (fun j : deodharIndex G expression =>
    j.down.val ∈ equalSteps (ReductiveGroups.weylCoxeterSystem G.rootBase) expression)

private def omittedIndexEquiv :
    (deodharEqualPositions G expression) ≃ ULift.{u}
      {j : Fin word.length // j ∈ equalSteps
        (ReductiveGroups.weylCoxeterSystem G.rootBase) expression} := by
  classical
  refine {
    toFun := fun j => ⟨⟨j.val.down.val, ?_⟩⟩
    invFun := fun j => ⟨⟨⟨j.down.val, Or.inl j.down.property⟩⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · simpa only [deodharEqualPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      using j.property
  · simp only [deodharEqualPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact j.down.property
  · intro j
    rfl
  · intro j
    rfl

private def decreasingIndexEquiv :
    {j : deodharIndex G expression // j ∉ deodharEqualPositions G expression} ≃ ULift.{u}
      {j : Fin word.length // j ∈ negativeSteps
        (ReductiveGroups.weylCoxeterSystem G.rootBase) expression} := by
  classical
  refine {
    toFun := fun j => ⟨⟨j.val.down.val, ?_⟩⟩
    invFun := fun j => ⟨⟨⟨j.down.val, Or.inr j.down.property⟩⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h := j.val.down.property
    have he : j.val.down.val ∉ equalSteps
        (ReductiveGroups.weylCoxeterSystem G.rootBase) expression := by
      simpa only [deodharEqualPositions, Finset.mem_filter, Finset.mem_univ, true_and]
        using j.property
    exact h.resolve_left he
  · simp only [deodharEqualPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    intro he
    exact j.down.property.2 he.symm
  · intro j
    rfl
  · intro j
    rfl

end SchubertGeometry
