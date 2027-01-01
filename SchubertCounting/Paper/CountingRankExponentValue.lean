module

public import SchubertCounting.Paper.CountingRankValuations

/-! # Exponent rows for the checked rank-fourteen valuation equations -/

@[expose] public section

namespace Counting.RankExample.PathValuation

open Finset

private theorem sum_rowAt {m : ℕ} (v : Fin m → ValueRow) (j : Digit) (i : ℕ) (a : ℤ) :
    (∑ k : Fin m, if i = k.val then a * v k j else 0) = a * rowAt v i j := by
  classical
  by_cases hi : i < m
  · let k : Fin m := ⟨i, hi⟩
    rw [sum_eq_single k, rowAt, dite_eq_left hi]
    · exact ite_eq_left rfl
    · intro t _ ht
      exact ite_eq_right (fun h => ht (Fin.ext h.symm))
    · intro hk
      exact False.elim (hk (mem_univ k))
  · rw [rowAt, dite_eq_right hi, Pi.zero_apply, mul_zero]
    apply sum_eq_zero
    intro k _
    exact ite_eq_right (fun (h : i = k.val) => hi (h.symm ▸ k.isLt))

private theorem increments_eq_sum {m : ℕ} (v : Fin m → ValueRow) (j : Digit)
    (xs : List (ℕ × ℤ)) :
    (xs.map fun (i, a) => a * rowAt v i j).sum =
      ∑ k : Fin m, (ExampleProfile.exponent ⟨0, xs⟩ k.val) * v k j := by
  classical
  induction xs with
  | nil => simp [ExampleProfile.exponent]
  | cons e xs ih =>
    obtain ⟨i, a⟩ := e
    have he (k : Fin m) :
        (ExampleProfile.exponent ⟨0, (i, a) :: xs⟩ k.val) * v k j =
          (if i = k.val then a * v k j else 0) +
            (ExampleProfile.exponent ⟨0, xs⟩ k.val) * v k j := by
      by_cases h : i = k.val
      · simp only [ExampleProfile.exponent, List.filterMap_cons, h, ↓reduceIte, List.sum_cons,
          add_mul]
      · simp only [ExampleProfile.exponent, List.filterMap_cons, h, ↓reduceIte, zero_add]
    rw [List.map_cons, List.sum_cons, ih, sum_congr rfl (fun k _ => he k), sum_add_distrib,
      sum_rowAt]

/-- The propagated valuation is the dot product of the propagated exponent row
with the scaled parameters, in the same column order as the example matrix. -/
theorem exponentValue_eq_sum (second : Bool) (p : ExampleProfile) (j : Digit) :
    exponentValue second p j = ∑ i : Fin 60, p.exponent i.val * parameterRow second i j := by
  exact increments_eq_sum (parameterRow second) j p.increments

end Counting.RankExample.PathValuation
