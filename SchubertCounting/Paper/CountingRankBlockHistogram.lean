module

public import SchubertCounting.Paper.CountingBlockRepeatedLabels
public import SchubertCounting.Paper.CountingRankBlockCount
public import SchubertCounting.Paper.CountingRankExampleExact

/-! # The weight histogram in the repeated rank-fourteen example -/

@[expose] public section

namespace Counting.RankExample

open SchubertIntersections

private theorem exists_twoLabels_equiv_bool {α : Type*} [DecidableEq α]
    (S : Finset α) (weight : α → ℕ) (x y : α)
    (hEq : S = {x, y}) (hx : weight x = 2) (hy : weight y = 1) :
    ∃ e : ↥S ≃ Bool, ∀ j, weight j.val = if e j = true then 2 else 1 := by
  let two : ↥S := ⟨x, by rw [hEq]; simp⟩
  let one : ↥S := ⟨y, by rw [hEq]; simp⟩
  have hNe : one ≠ two := by
    intro h
    have hw := congrArg (fun j : ↥S => weight j.val) h
    change weight y = weight x at hw
    rw [hy, hx] at hw
    omega
  have hEither (j : ↥S) : j = two ∨ j = one := by
    have hj : j.val ∈ ({x, y} : Finset α) := hEq ▸ j.property
    rcases Finset.mem_insert.mp hj with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  let e : ↥S ≃ Bool :=
    { toFun := fun j => if j = two then true else false
      invFun := fun b => if b = true then two else one
      left_inv := fun j => by
        rcases hEither j with rfl | rfl
        · simp
        · simp [hNe]
      right_inv := fun b => by cases b <;> simp [hNe] }
  refine ⟨e, fun j => ?_⟩
  change weight j.val = if (if j = two then true else false) = true then 2 else 1
  rcases hEither j with rfl | rfl
  · change weight x = if (if two = two then true else false) = true then 2 else 1
    simpa using hx
  · change weight y = if (if one = two then true else false) = true then 2 else 1
    simpa [hNe] using hy

attribute [local irreducible] exampleU exampleV exampleW exampleLabel

/-- The two base labels are distinguished by their weights, with `true`
representing the label of weight two. -/
theorem exists_example_stdChartLabels_equiv_bool :
    ∃ e : StdChartLabels exampleU exampleV exampleW ≃ Bool,
      ∀ j, j.val.weight = if e j = true then 2 else 1 := by
  classical
  obtain ⟨hEq, h₂, h₁, -⟩ := example_labels_exact
  exact exists_twoLabels_equiv_bool _ Label.weight _ _ hEq h₂ h₁

/-- For the direct sum of `k` copies of the appendix triple, there are
exactly `k.choose j` labels of weight `2 ^ j`, and the largest weight
is `2 ^ k`. -/
theorem example_repeated_label_histogram (k : ℕ) :
    let J := StdChartLabels (repeatBlockPerm exampleU k) (repeatBlockPerm exampleV k)
      (repeatBlockPerm exampleW k)
    (∀ j, Nat.card {l : J // l.val.weight = 2 ^ j} = k.choose j) ∧
      (∀ l : J, l.val.weight ≤ 2 ^ k) ∧ ∃ l : J, l.val.weight = 2 ^ k := by
  have hc : schubertCoefficient exampleU exampleV exampleW ≠ 0 := by
    rw [example_schubert_count]; decide
  obtain ⟨e, he⟩ := exists_stdChartLabels_repeatPerm_equiv exampleU exampleV exampleW hc k
  obtain ⟨bE, hb⟩ := exists_example_stdChartLabels_equiv_bool
  exact labelProduct_weight_histogram k e bE (fun j => j.val.weight) (fun j => j.val.weight) hb he

end Counting.RankExample
