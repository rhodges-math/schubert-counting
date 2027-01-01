module

public import SchubertCounting.Paper.CountingRankLabelCodes
public import SchubertCounting.Paper.CountingRankSecondRows

/-! # The bounded roots and exponent rows of the second rank-fourteen label -/

@[expose] public section

namespace Counting.RankExample

private theorem exponent_abs_bound (l : List (ℕ × ℤ)) (j : ℕ)
    (h : ∀ a ∈ l, |a.2| ≤ 1) :
    |(ExampleProfile.exponent ⟨0, l⟩ j)| ≤ (l.length : ℤ) := by
  induction l with
  | nil => simp [ExampleProfile.exponent]
  | cons a l ih =>
    obtain ⟨i, a⟩ := a
    have h₁ := h (i, a) List.mem_cons_self
    have h₂ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change |a| ≤ 1 at h₁
    have h₂' : |(l.filterMap (fun x => if x.1 = j then some x.2 else none)).sum| ≤
        (l.length : ℤ) := by
      simpa only [ExampleProfile.exponent] using h₂
    simp only [ExampleProfile.exponent]
    by_cases he : i = j
    · simp only [List.filterMap_cons, he, ↓reduceIte, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans (by omega)
    · simp only [List.filterMap_cons, he, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

private def boundedRows (rows : List ExampleProfile) : Bool :=
  rows.all fun p =>
    decide (p.increments.length ≤ 45) && p.increments.all (fun a => decide (|a.2| ≤ (1 : ℤ)))

private theorem bound_of_rowList {rows : List ExampleProfile} (h : boundedRows rows = true)
    (i j : ℕ) : |(rows.toArray[i]?.map (·.exponent j)).getD 0| ≤ 45 := by
  rw [List.getElem?_toArray]
  cases hi : rows[i]? with
  | none => simp
  | some p =>
    have hmem : p ∈ rows := List.mem_of_getElem? hi
    have hp := List.all_eq_true.1 h p hmem
    change (decide (p.increments.length ≤ 45) &&
      p.increments.all (fun a => decide (|a.2| ≤ (1 : ℤ)))) = true at hp
    rw [Bool.and_eq_true] at hp
    obtain ⟨hn, hc⟩ := hp
    have hb := exponent_abs_bound p.increments j (fun a ha =>
      of_decide_eq_true (List.all_eq_true.1 hc a ha))
    have hn' : p.increments.length ≤ 45 := of_decide_eq_true hn
    change |p.exponent j| ≤ 45
    exact hb.trans (by exact_mod_cast hn')

private theorem secondRows_bounded : boundedRows secondRows = true := by
  decide +kernel

/-- The second traversed exponent matrix satisfies the required label bound. -/
theorem second_example_exponents_bounded :
    ∀ i j : Fin 60, |exampleExponentMatrix true i j| ≤ (45 : ℤ) := by
  rw [second_matrix_rows]
  exact fun i j => bound_of_rowList secondRows_bounded i.val j.val

end Counting.RankExample
