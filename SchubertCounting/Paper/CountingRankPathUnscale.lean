module

public import SchubertCounting.Paper.CountingRankPathOutputs
public import SchubertCounting.Paper.CountingRankPathCoefficients

/-! # Solving the normalized path equations solves the update system -/

@[expose] public section

namespace Counting.RankExample

open PathValuation ForestReduction SeriesFields IterPuiseux Matrix
attribute [local irreducible] exampleWalkParent exampleWalkProfile exampleTermPosition

local notation "K" => IterPuiseux (numLower 14)
local notation "a" => Fin.revPerm * exampleU
local notation "z" => exampleZ
local notation "X" => fun s => xPart (paramCount a z) (examplePathParameters s)
local notation "Y" => fun s => yPart (paramCount a z) (examplePathParameters s)

private theorem eval_walkAssignment (second : Bool) (y : Fin 412 → K)
    {t : ExampleTerm} {j : Fin 412} (h : (exampleWalkEquiv second j).val = t.vertex) :
    t.eval (X second) (Y second) (exampleWalkAssignment second y) =
      PathValuation.scaledTerm second t (exampleWalkProfile second j) * y j := by
  rw [ExampleTerm.eval, ← h, exampleWalkAssignment_at, PathValuation.scaledTerm, exampleWalkScale,
    mul_assoc]

private theorem unscalePair {E : Type} [Field E] {n : ℕ}
    (rows : Fin n → Option (PathRow n E)) (y : Fin n → E) (i p : Fin n)
    (d b : E) (hd : d ≠ 0) (hRow : rows i = some ⟨p, b / d, none⟩)
    (h : (pathSquare rows *ᵥ y) i = 0) : d * y i + b * y p = 0 := by
  rw [pathSquare_mulVec, hRow] at h
  simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, add_zero] at h
  have hh := congrArg (d * ·) h
  have he : d * (b / d) = b := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd]
  simpa only [mul_add, mul_zero, ← mul_assoc, he] using hh

private theorem unscaleTriple {E : Type} [Field E] {n : ℕ}
    (rows : Fin n → Option (PathRow n E)) (y : Fin n → E) (i p o : Fin n)
    (d b u : E) (hd : d ≠ 0) (hRow : rows i = some ⟨p, b / d, some (o, u / d)⟩)
    (h : (pathSquare rows *ᵥ y) i = 0) : d * y i + b * y p + u * y o = 0 := by
  rw [pathSquare_mulVec, hRow] at h
  simp only [Option.map_some, Option.getD_some] at h
  exact path_unscale d b u (y i) (y p) (y o) hd (by simpa only [add_assoc] using h)

private theorem exampleWalkChoice_sum_zero (second : Bool) (y : Fin 412 → K)
    {i : Fin 412} {e : ℕ} {p c : ExampleTerm} (hs : exampleWalkStep second i = .edge e p c)
    {C : ExampleChoice} (hC : (walkChoices second)[e]? = some C)
    (hOrder : (C.first = p ∧ C.second = c) ∨ (C.second = p ∧ C.first = c))
    (h : (pathSquare (examplePathRows second) *ᵥ y) i = 0) :
    (C.terms.map fun t =>
      t.eval (X second) (Y second) (exampleWalkAssignment second y)).sum = 0 := by
  let f (t : ExampleTerm) := t.eval (X second) (Y second) (exampleWalkAssignment second y)
  have hp : (exampleWalkEquiv second (exampleWalkParent second i)).val = p.vertex :=
    (exampleWalkParent_vertex second i).trans (congrArg ExampleWalkStep.parentVertex hs)
  have hc : (exampleWalkEquiv second i).val = c.vertex :=
    (exampleWalkEquiv_vertex second i).trans (congrArg ExampleWalkStep.vertex hs)
  have hParen := eval_walkAssignment second y (t := p) (j := exampleWalkParent second i) hp
  have hChild := eval_walkAssignment second y (t := c) (j := i) hc
  have hd := PathValuation.scaledTerm_ne_zero second c (exampleWalkProfile second i)
  have hRow := examplePathRows_edge second (i := i) (eq := e) (parent := p) (child := c) hs hC
  have he : f c + f p + (C.omitted.map f).getD 0 = 0 := by
    cases ht : C.omitted with
    | none =>
      simp only [ht, Option.map_none] at hRow
      simp only [Option.map_none, Option.getD_none, add_zero]
      simp only [f, hChild, hParen]
      exact @unscalePair K _ 412 (examplePathRows second) y i (exampleWalkParent second i)
        (PathValuation.scaledTerm second c (exampleWalkProfile second i))
        (PathValuation.scaledTerm second p (exampleWalkProfile second (exampleWalkParent second i)))
        hd hRow h
    | some t =>
      obtain ⟨_, _, _, _, _, hBound⟩ := exampleChoice_at (walkChoices_decode second).1 hC
      have htB := hBound t (by simp [ExampleChoice.terms, ht])
      have hO := eval_walkAssignment second y (t := t) (j := exampleTermPosition second t)
        (exampleTermPosition_vertex second t htB)
      simp only [ht, Option.map_some] at hRow
      simp only [Option.map_some, Option.getD_some]
      simp only [f, hChild, hParen, hO]
      exact @unscaleTriple K _ 412 (examplePathRows second) y i (exampleWalkParent second i)
        (exampleTermPosition second t)
        (PathValuation.scaledTerm second c (exampleWalkProfile second i))
        (PathValuation.scaledTerm second p
          (exampleWalkProfile second (exampleWalkParent second i)))
        (PathValuation.scaledTerm second t
          (exampleWalkProfile second (exampleTermPosition second t)))
        hd hRow h
  have hTerms : (C.terms.map f).sum = f c + f p + (C.omitted.map f).getD 0 := by
    rcases C with ⟨first, secondTerm, omitted⟩
    rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases omitted <;>
      simp only [ExampleChoice.terms, Option.toList_none, Option.toList_some, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Option.map_none, Option.map_some,
        Option.getD_some, Option.getD_none] <;> abel
  exact hTerms.trans he

/-- The exact traversal contains every original update, so an unscaled
solution satisfies all the recorded incidence equations. -/
theorem examplePathUpdates_hold (second : Bool) (y : Fin 412 → K)
    (hy : ∀ i, (exampleWalkStep second i).rootIndex = none →
      (pathSquare (examplePathRows second) *ᵥ y) i = 0) :
    ∀ u ∈ exampleUpdates, u.Holds (X second) (Y second) (exampleWalkAssignment second y) := by
  intro u hu
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hu
  have hkL := (List.getElem?_eq_some_iff.mp hk).choose
  have hkB : k < 367 := example_update_counts.2.1 ▸ hkL
  obtain ⟨i, r, hc, hs⟩ := exampleWalkEdge_covers second ⟨k,hkB⟩
  obtain ⟨u', _, hu', hPerm, -, -⟩ := exampleChoice_at (walkChoices_decode second).1 hc
  have hSame : u' = u := Option.some.inj (hu'.symm.trans hk)
  subst u'
  apply ExampleChoice.holds_of_sum hPerm
  rcases hs with hs | hs
  · exact exampleWalkChoice_sum_zero second y hs hc (.inl ⟨rfl,rfl⟩)
      (hy i (by rw [hs]; rfl))
  · exact exampleWalkChoice_sum_zero second y hs hc (.inr ⟨rfl,rfl⟩)
      (hy i (by rw [hs]; rfl))

end Counting.RankExample
