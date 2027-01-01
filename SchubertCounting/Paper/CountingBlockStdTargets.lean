module

public import SchubertCounting.Paper.CountingBlockSolutionProduct
public import SchubertCounting.Paper.CountingBlockWeightOrder
public import SchubertCounting.Paper.CountingFormula

/-! # The standard Puiseux target on consecutive blocks -/

@[expose] public section

namespace Counting

open SeriesFields Matrix

variable {m n : ℕ}

private theorem valuedTarget_stdWeight_block (s : ℕ) (h : s + m ≤ n) :
    let f (i : Fin m) : Fin n := ⟨s + i.val, (Nat.add_lt_add_left i.isLt s).trans_le h⟩
    (valuedTarget (stdWeight (n := n))).submatrix f f =
      valuedTarget (blockWeightMap s h ∘ stdWeight (n := m)) := by
  intro f
  ext i j
  by_cases hij : j ≤ i
  · have hGlobal : f j ≤ f i := Nat.add_le_add_left hij s
    simp only [submatrix_apply, valuedTarget, dite_eq_left hGlobal, dite_eq_left hij,
      Function.comp_apply]
    exact congrArg (IterPuiseux.monomial (numLower n))
      (stdWeight_blockLowerPosition s h (LowerPos.mk i j hij))
  · have hGlobal : ¬ f j ≤ f i := fun hh => hij (Nat.le_of_add_le_add_left hh)
    simp only [submatrix_apply, valuedTarget, dite_eq_right hGlobal, dite_eq_right hij]

/-- The low block of the full target is the standard component target with its
weights embedded in the full space. -/
theorem lowChartTarget_valuedTarget_stdWeight (m n : ℕ) :
    lowChartTarget (m := m) (n := n) (valuedTarget (stdWeight (n := m + n))) =
      valuedTarget (blockWeightMap 0 (by simpa only [Nat.zero_add] using Nat.le_add_left n m) ∘
        stdWeight (n := n)) := by
  let h : 0 + n ≤ m + n := by simpa only [Nat.zero_add] using Nat.le_add_left n m
  let f (i : Fin n) : Fin (m + n) := ⟨0 + i.val, (Nat.add_lt_add_left i.isLt 0).trans_le h⟩
  have hf : f = Fin.castLE (Nat.le_add_left n m) := funext fun i => Fin.ext (Nat.zero_add i.val)
  have he := valuedTarget_stdWeight_block 0 h
  change (valuedTarget (stdWeight (n := m + n))).submatrix f f =
    valuedTarget (blockWeightMap 0 h ∘ stdWeight (n := n)) at he
  rw [hf] at he
  exact he

/-- The high block has the same form, translated by the size of the low block. -/
theorem highChartTarget_valuedTarget_stdWeight (m n : ℕ) :
    highChartTarget (m := m) (n := n) (valuedTarget (stdWeight (n := m + n))) =
      valuedTarget (blockWeightMap n (Nat.add_comm n m).le ∘ stdWeight (n := m)) := by
  let h : n + m ≤ m + n := (Nat.add_comm n m).le
  let f (i : Fin m) : Fin (m + n) := ⟨n + i.val, (Nat.add_lt_add_left i.isLt n).trans_le h⟩
  have hf : f = fun i => Fin.addNat i n := funext fun i => Fin.ext (Nat.add_comm n i.val)
  have he := valuedTarget_stdWeight_block n h
  change (valuedTarget (stdWeight (n := m + n))).submatrix f f =
    valuedTarget (blockWeightMap n h ∘ stdWeight (n := m)) at he
  rw [hf] at he
  exact he

end Counting
