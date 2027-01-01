module

public import SchubertCounting.Paper.CountingRankUpdates

/-! # The original equations recorded by a choice of retained terms -/

@[expose] public section

namespace Counting.RankExample

variable {K : Type*} [Ring K]

/-- All terms of a retained pair, including the omitted term when present. -/
def ExampleChoice.terms (c : ExampleChoice) : List ExampleTerm :=
  c.first :: c.second :: c.omitted.toList

/-- The signed scalar multiplying the variable in an elementary update. -/
def ExampleTerm.scalar (t : ExampleTerm) (x y : ℕ → K) : K :=
  (if t.negative then -1 else 1) *
    (t.letter.map fun j => if j < 16 then x j else y (j - 16)).getD 1

/-- Evaluate a signed term on a variable assignment. -/
def ExampleTerm.eval (t : ExampleTerm) (x y v : ℕ → K) : K :=
  t.scalar x y * v t.vertex

/-- Splitting a polynomial into its retained and omitted terms leaves the
equation of the original update unchanged. -/
theorem ExampleUpdate.holds_iff_sum (u : ExampleUpdate) (x y v : ℕ → K) :
    u.Holds x y v ↔ (u.terms.map fun t => t.eval x y v).sum = 0 := by
  rcases u with ⟨new, old, source, letter⟩
  by_cases hl : letter < 16
  · have hn : ¬ 16 ≤ letter := not_le_of_gt hl
    cases old <;> simp [Holds, terms, ExampleTerm.eval, ExampleTerm.scalar, coefficientAt,
      hl, hn, neg_add_eq_sub, sub_eq_zero] <;> exact eq_comm
  · have hp : 16 ≤ letter := Nat.le_of_not_gt hl
    cases old <;> simp [Holds, terms, ExampleTerm.eval, ExampleTerm.scalar, coefficientAt,
      hl, hp, neg_add_eq_sub, sub_eq_zero] <;> exact eq_comm

/-- Each row of a decoded path lists the original update terms in some order. -/
theorem decodeChoices_forall₂ {updates : List ExampleUpdate} {digits : List ℕ}
    {choices : List ExampleChoice} (h : decodeChoices updates digits = some choices) :
    List.Forall₂ (fun u c => c.terms.Perm u.terms) updates choices := by
  induction updates generalizing digits choices with
  | nil =>
    cases digits <;> simp [decodeChoices] at h
    subst choices
    exact List.Forall₂.nil
  | cons u rest ih =>
    let a : ExampleTerm := ⟨u.new, none, true⟩
    let c : ExampleTerm := ⟨u.source, some u.letter, decide (16 ≤ u.letter)⟩
    have step (C : ExampleChoice) (ds : List ℕ) (hp : C.terms.Perm u.terms)
        (hs : (decodeChoices rest ds).map (C :: ·) = some choices) :
        List.Forall₂ (fun u c => c.terms.Perm u.terms) (u :: rest) choices := by
      obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact .cons hp (ih htail)
    cases ho : u.old with
    | none =>
      have hp : u.terms = [a, c] := by simp [ExampleUpdate.terms, a, c, ho]
      apply step ⟨a, c, none⟩ digits
      · rw [hp]
        rfl
      · simpa only [decodeChoices, hp] using h
    | some old =>
      let b : ExampleTerm := ⟨old, none, false⟩
      have hp : u.terms = [a, b, c] := by simp [ExampleUpdate.terms, a, b, c, ho]
      cases digits with
      | nil => simp [decodeChoices, hp] at h
      | cons d ds =>
        rcases d with _ | _ | _ | d
        · apply step ⟨b, c, some a⟩ ds
          · rw [hp]
            change [b, c, a].Perm [a, b, c]
            apply List.Perm.trans (List.Perm.cons b (List.Perm.swap a c []))
            exact List.Perm.swap a b [c]
          · simpa only [decodeChoices, hp] using h
        · apply step ⟨a, c, some b⟩ ds
          · rw [hp]
            exact List.Perm.cons a (List.Perm.swap b c [])
          · simpa only [decodeChoices, hp] using h
        · apply step ⟨a, b, some c⟩ ds
          · rw [hp]
            rfl
          · simpa only [decodeChoices, hp] using h
        · simp [decodeChoices, hp] at h

/-- A zero sum for the terms of a decoded choice gives the recorded update equation
itself. -/
theorem ExampleChoice.holds_of_sum {u : ExampleUpdate} {c : ExampleChoice}
    (hc : c.terms.Perm u.terms) (x y v : ℕ → K)
    (h : (c.terms.map fun t => t.eval x y v).sum = 0) : u.Holds x y v := by
  refine (u.holds_iff_sum x y v).2 ?_
  exact (hc.map (fun t => t.eval x y v)).sum_eq.symm.trans h


/-- The appendix record numbers each term by a vertex in the update graph.
The variables in a single equation are distinct. -/
theorem exampleUpdates_terms_valid {u : ExampleUpdate} (hu : u ∈ exampleUpdates) :
    (u.terms.map ExampleTerm.vertex).Nodup ∧ ∀ t ∈ u.terms, t.vertex < 412 := by
  have h : exampleUpdates.all (fun u => decide (u.terms.map ExampleTerm.vertex).Nodup &&
    u.terms.all (fun t => decide (t.vertex < 412))) = true := by decide +kernel
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using
    (List.all_eq_true.mp h) u hu

/-- The exact equation read at an index of the decoded choices carries all
the original update terms and the same distinct, bounded vertices. -/
theorem exampleChoice_at {digits : List ℕ} {choices : List ExampleChoice}
    (h : decodeChoices exampleUpdates digits = some choices)
    {i : ℕ} {c : ExampleChoice} (hc : choices[i]? = some c) :
    ∃ u ∈ exampleUpdates, exampleUpdates[i]? = some u ∧
      c.terms.Perm u.terms ∧ (c.terms.map ExampleTerm.vertex).Nodup ∧
        ∀ t ∈ c.terms, t.vertex < 412 := by
  have hF := decodeChoices_forall₂ h
  obtain ⟨hi, hc'⟩ := List.getElem?_eq_some_iff.mp hc
  have hu : i < exampleUpdates.length := hF.length_eq.symm ▸ hi
  let u : ExampleUpdate := List.get exampleUpdates ⟨i, hu⟩
  have hPerm := hF.get hu hi
  change choices.get ⟨i, hi⟩ = c at hc'
  change (choices.get ⟨i, hi⟩).terms.Perm u.terms at hPerm
  rw [hc'] at hPerm
  have hMem : u ∈ exampleUpdates := List.get_mem _ _
  obtain ⟨hNd, hBound⟩ := exampleUpdates_terms_valid hMem
  refine ⟨u, hMem, ?_, hPerm, (hPerm.map ExampleTerm.vertex).nodup_iff.mpr hNd,
    fun t ht => hBound t (hPerm.mem_iff.mp ht)⟩
  exact List.getElem?_eq_some_iff.mpr ⟨hu, rfl⟩


end Counting.RankExample
