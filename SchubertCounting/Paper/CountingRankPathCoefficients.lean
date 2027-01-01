module

public import SchubertCounting.Paper.CountingRankWalkComponents
public import SchubertCounting.Paper.CountingRankPathValues
public import SchubertCounting.Paper.CountingRankPathNormalize

/-! # The normalized coefficients of the two appendix walks -/

@[expose] public section

namespace Counting.RankExample

open PathValuation ForestReduction SeriesFields IterPuiseux

local notation "N" => numLower 14
local notation "K" => IterPuiseux N
local notation "ν" => IterPuiseux.val N

/-- Convert the original number of a term to its traversal position. -/
noncomputable def exampleTermPosition (second : Bool) (t : ExampleTerm) : Fin 412 :=
  (exampleWalkEquiv second).symm ⟨t.vertex % 412, Nat.mod_lt _ (by decide)⟩

/-- The walk position of a term is at the vertex of the term. -/
theorem exampleTermPosition_vertex (second : Bool) (t : ExampleTerm) (ht : t.vertex < 412) :
    (exampleWalkEquiv second (exampleTermPosition second t)).val = t.vertex := by
  simp only [exampleTermPosition, Equiv.apply_symm_apply, Nat.mod_eq_of_lt ht]

/-- Each nonroot row divides its original equation by the scaled child term. -/
noncomputable def examplePathRows (second : Bool) (i : Fin 412) : Option (PathRow 412 K) :=
  match exampleWalkStep second i with
  | .root _ _ => none
  | .edge eq parent child =>
      let p := exampleWalkParent second i
      let d := PathValuation.scaledTerm second child (exampleWalkProfile second i)
      let omitted := ((walkChoices second)[eq]?).bind ExampleChoice.omitted
      some ⟨p, PathValuation.scaledTerm second parent (exampleWalkProfile second p) / d,
        omitted.map fun t =>
          let o := exampleTermPosition second t
          (o, PathValuation.scaledTerm second t (exampleWalkProfile second o) / d)⟩

/-- The path row of an edge step is read from the choice of its equation. -/
theorem examplePathRows_edge (second : Bool) {i : Fin 412} {eq : ℕ}
    {parent child : ExampleTerm} (h : exampleWalkStep second i = .edge eq parent child)
    {C : ExampleChoice} (hc : (walkChoices second)[eq]? = some C) :
    let p := exampleWalkParent second i
    let d := PathValuation.scaledTerm second child (exampleWalkProfile second i)
    examplePathRows second i =
      some ⟨p, PathValuation.scaledTerm second parent (exampleWalkProfile second p) / d,
        C.omitted.map fun t =>
          let o := exampleTermPosition second t
          (o, PathValuation.scaledTerm second t (exampleWalkProfile second o) / d)⟩ := by
  simp only [examplePathRows, h, hc, Option.bind_some]

/-- An edge step of the walk comes from a recorded choice whose two terms are its endpoints. -/
theorem exampleChoice_of_edge (second : Bool) {i : Fin 412} {eq : ℕ}
    {p c : ExampleTerm} (h : exampleWalkStep second i = .edge eq p c) :
    ∃ C, (walkChoices second)[eq]? = some C ∧
      ((C.first = p ∧ C.second = c) ∨ (C.second = p ∧ C.first = c)) := by
  have hCode : 105 ≤ walkCodeAt second i.val := by
    by_contra hn
    obtain ⟨_, _, hr⟩ := exampleWalkStep_root second i (Nat.lt_of_not_ge hn)
    rw [h] at hr
    cases hr
  obtain ⟨C, hC, hRow⟩ := exampleWalkStep_edge second i hCode
  split at hRow
  · have he := hRow.symm.trans h
    injection he with heqp hp hc
    exact ⟨C, heqp ▸ hC, .inl ⟨hp, hc⟩⟩
  · have he := hRow.symm.trans h
    injection he with heqp hp hc
    exact ⟨C, heqp ▸ hC, .inr ⟨hp, hc⟩⟩

private theorem exampleWalkChoice_comparisons {second : Bool} (hV : CheckedValuationPath second)
    {i : ℕ} {C : ExampleChoice} (hc : (walkChoices second)[i]? = some C) :
    ChoiceComparisons second (walkProfileTable second) C := by
  obtain ⟨pr, cs, hp, hcs, -, hCheck⟩ := hV
  have he : cs = walkChoices second :=
    Option.some.inj (hcs.symm.trans (walkChoices_decode second).1)
  subst cs
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp hc
  have hm : C ∈ walkChoices second := h ▸ List.getElem_mem hi
  simpa only [walkProfileTable, hp, Option.getD_some] using hCheck C hm

/-- With the chosen traversal orientation, the retained terms have equal value
and the third term, if present, has strictly higher value. -/
theorem examplePathRow_comparisons {second : Bool} (hV : CheckedValuationPath second)
    {i : Fin 412} {eq : ℕ} {p c : ExampleTerm} (h : exampleWalkStep second i = .edge eq p c)
    {C : ExampleChoice} (hc : (walkChoices second)[eq]? = some C)
    (hOrder : (C.first = p ∧ C.second = c) ∨ (C.second = p ∧ C.first = c)) :
    let pRow := exampleWalkParent second i
    termValue second (exampleWalkProfile second pRow) p =
      termValue second (exampleWalkProfile second i) c ∧
      ∀ t, C.omitted = some t → t.vertex < 412 ∧
        toLex (termValue second (exampleWalkProfile second i) c) <
          toLex (termValue second (exampleWalkProfile second (exampleTermPosition second t))
            t) := by
  intro pRow
  have hParent := exampleWalkParent_vertex second i
  rw [h] at hParent
  have hp := exampleWalkProfile_lookup second pRow
  rw [← exampleWalkEquiv_vertex,
    show (exampleWalkEquiv second pRow).val = p.vertex from hParent] at hp
  have hi := exampleWalkProfile_lookup second i
  rw [h] at hi
  change walkProfileAt (walkProfileTable second) c.vertex = some (exampleWalkProfile second i) at hi
  have hCmp : ChoiceComparisons second (walkProfileTable second) ⟨p, c, C.omitted⟩ := by
    have hm := exampleWalkChoice_comparisons hV hc
    rcases C with ⟨first, last, o⟩
    rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · obtain ⟨p₀, q₀, hp₀, hq₀, hEq, hGt⟩ := hm
      refine ⟨q₀, p₀, hq₀, hp₀, hEq.symm, fun t ht => ?_⟩
      obtain ⟨a, ha, ha'⟩ := hGt t ht
      exact ⟨a, ha, hEq ▸ ha'⟩
  obtain ⟨p₀, q₀, hp₀, hq₀, hEq, hGt⟩ := hCmp
  change walkProfileAt (walkProfileTable second) p.vertex = some p₀ at hp₀
  change walkProfileAt (walkProfileTable second) c.vertex = some q₀ at hq₀
  rw [hp] at hp₀
  rw [hi] at hq₀
  rcases Option.some.inj hp₀ with rfl
  rcases Option.some.inj hq₀ with rfl
  refine ⟨hEq, fun t ht => ?_⟩
  obtain ⟨_, _, _, _, _, hBound⟩ := exampleChoice_at (walkChoices_decode second).1 hc
  have htB := hBound t (by simp [ExampleChoice.terms, ht])
  obtain ⟨a, ha, ha'⟩ := hGt t ht
  change walkProfileAt (walkProfileTable second) t.vertex = some a at ha
  have ha'' := exampleWalkProfile_lookup second (exampleTermPosition second t)
  rw [← exampleWalkEquiv_vertex, exampleTermPosition_vertex second t htB, ha] at ha''
  have hProfile : a = exampleWalkProfile second (exampleTermPosition second t) :=
    Option.some.inj ha''
  refine ⟨htB, ?_⟩
  rw [← hProfile, ← hEq]
  exact ha'

private theorem examplePathRows_valid {second : Bool} (hV : CheckedValuationPath second)
    (i : Fin 412) :
    match exampleWalkStep second i with
    | .root _ _ => examplePathRows second i = none
    | .edge _ _ _ => ∃ row, examplePathRows second i = some row ∧
        row.parent = exampleWalkParent second i ∧ ν row.parentCoeff = 0 ∧
        ∀ j d, row.omitted = some (j,d) → j ≠ i ∧ j ≠ row.parent ∧ 0 < ν d := by
  cases hStep : exampleWalkStep second i with
  | root o v => simp only [examplePathRows, hStep]
  | edge e p c =>
    obtain ⟨C, hC, hOrder⟩ := exampleChoice_of_edge second hStep
    have hNorm := examplePathRows_edge second hStep hC
    dsimp only at hNorm
    obtain ⟨hEqual, hOmit⟩ := examplePathRow_comparisons hV hStep hC hOrder
    refine ⟨_, hNorm, rfl, val_scaledTerm_ratio_eq_zero second _ _ _ _ hEqual, ?_⟩
    intro j d hO
    cases hTerm : C.omitted with
    | none => simp [hTerm] at hO
    | some t =>
      obtain ⟨ht, hLt⟩ := hOmit t hTerm
      have hs : _ = (j,d) := Option.some.inj (by simpa only [hTerm, Option.map_some] using hO)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      obtain ⟨_, _, _, _, hNd, _⟩ := exampleChoice_at (walkChoices_decode second).1 hC
      have hN : [C.first.vertex, C.second.vertex, t.vertex].Nodup := by
        simpa [ExampleChoice.terms, hTerm] using hNd
      have hFirst : t.vertex ≠ C.first.vertex := fun he =>
        (List.nodup_cons.mp hN).1 (by simp [he])
      have hSecond : t.vertex ≠ C.second.vertex := fun he =>
        (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (by simp [he])
      have hNe : t.vertex ≠ c.vertex ∧ t.vertex ≠ p.vertex := by
        rcases hOrder with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · exact ⟨hc ▸ hSecond, hp ▸ hFirst⟩
        · exact ⟨hc ▸ hFirst, hp ▸ hSecond⟩
      have hT := exampleTermPosition_vertex second t ht
      have hP := exampleWalkParent_vertex second i
      rw [hStep] at hP
      have hI := exampleWalkEquiv_vertex second i
      rw [hStep] at hI
      refine ⟨fun he => hNe.1 (hT.symm.trans (he ▸ hI)),
        fun he => hNe.2 (hT.symm.trans (he ▸ hP)), val_scaledTerm_ratio_pos second _ _ _ _ hLt⟩

/-- The normalized square of a checked path is integral and reduces to the
traversal with the exact parent and component maps. -/
theorem examplePath_integral {second : Bool} (hV : CheckedValuationPath second) :
    ∃ (A : Matrix (Fin 412) (Fin 412) (ν).toValuation.valuationSubring)
      (F : Traversal 412 (IsLocalRing.ResidueField (ν).toValuation.valuationSubring)),
        (∀ i j, (A i j : K) = pathSquare (examplePathRows second) i j) ∧
        F.parent = exampleWalkParent second ∧ F.root = exampleWalkRoot second ∧
        A.map (IsLocalRing.residue (ν).toValuation.valuationSubring) = F.matrix := by
  let rows := examplePathRows second
  have hParent (i : Fin 412) :
      ((rows i).map PathRow.parent).getD i = exampleWalkParent second i := by
    have hv := examplePathRows_valid hV i
    have hFixed := (exampleWalkParent_fixed_iff second i)
    cases h : exampleWalkStep second i with
    | root o v =>
      simp only [h] at hv hFixed
      change rows i = none at hv
      rw [hv]
      exact ((hFixed.mpr rfl).symm)
    | edge e p c =>
      simp only [h] at hv
      obtain ⟨row, hRow, hP, -, -⟩ := hv
      change rows i = some row at hRow
      simpa only [hRow, Option.map_some, Option.getD_some] using hP
  have hRow (i) (row) (h : rows i = some row) :
      row.parent < i ∧ ν row.parentCoeff = 0 ∧
        ∀ j d, row.omitted = some (j,d) → j ≠ i ∧ j ≠ row.parent ∧ 0 < ν d := by
    have hv := examplePathRows_valid hV i
    cases hs : exampleWalkStep second i with
    | root o v =>
      simp only [hs] at hv
      change rows i = none at hv
      rw [hv] at h
      cases h
    | edge e p c =>
      simp only [hs] at hv
      obtain ⟨row', hr, hP, hCoeff, hRest⟩ := hv
      change rows i = some row' at hr
      rw [h] at hr
      obtain rfl := Option.some.inj hr
      refine ⟨?_, hCoeff, hRest⟩
      rw [hP]
      apply exampleWalkParent_before second i
      intro he
      have hb := (exampleWalkParent_fixed_iff second i).mp he
      rw [hs, ExampleWalkStep.rootIndex, Option.isSome_none] at hb
      cases hb
  have hRoot i row (h : rows i = some row) :
      exampleWalkRoot second row.parent = exampleWalkRoot second i := by
    have hp := hParent i
    simp only [h, Option.map_some, Option.getD_some] at hp
    rw [hp, exampleWalkRoot_parent]
  have hFix i (h : rows i = none) : exampleWalkRoot second i = i := by
    have hp := hParent i
    simp only [h, Option.map_none, Option.getD_none] at hp
    exact exampleWalkRoot_fixed second i hp.symm
  obtain ⟨A, F, hA, hFP, hFR, hRed⟩ := pathSquare_integral_traversal ν rows
    (exampleWalkRoot second) (fun i p hi => (hRow i p hi).1) hRoot hFix
    (fun i p hi => (hRow i p hi).2.1) (fun i p j d hi => (hRow i p hi).2.2 j d)
  exact ⟨A, F, hA, funext (fun i => (hFP i).trans (hParent i)), hFR, hRed⟩

end Counting.RankExample
