module

public import SchubertCounting.SchubertHardness.DiscrepancyParameters
public import Mathlib.Tactic.Positivity

/-! # Integer bit budgets for the sampling parameters

Elementary power-of-two bounds control the coefficient slots, derivative constant and
scalar precision factors without evaluating any transcendental value.
-/

@[expose] public section

namespace Sandwich

/-- The coordinate dimension is positive at positive rank. -/
theorem coordinateDimension_pos {n : ℕ} (hn : 0 < n) : 0 < coordinateDimension n := by
  unfold coordinateDimension
  positivity

/-- The dimension is at most its own power of two, including dimension zero. -/
theorem coordinateDimension_le_two_pow (n : ℕ) :
    coordinateDimension n ≤ 2 ^ coordinateDimension n :=
  (coordinateDimension n).lt_two_pow_self.le

/-- An elementary bound on the number of bits of the coefficient cap. -/
theorem coefficientCap_le_two_pow_budget (n : ℕ) :
    coefficientCap n ≤ 2 ^ (2 * coordinateDimension n ^ 2) := by
  unfold coefficientCap
  calc
    _ ≤ (2 ^ (2 * coordinateDimension n)) ^ coordinateDimension n :=
      pow_le_pow_left₀ (Nat.zero_le _)
        ((coordinateDimension n).lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))) _
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- The coefficient-cap slot family is never empty. -/
theorem one_le_coefficientCap (n : ℕ) : 1 ≤ coefficientCap n := by
  by_cases hd : coordinateDimension n = 0
  · simp [coefficientCap, hd]
  · have hpos : 0 < coordinateDimension n ^ coordinateDimension n :=
      pow_pos (by omega) _
    exact hpos

/-- The dyadic source mesh refines the target box radius. -/
theorem targetRadiusExponent_le_sourcePrecision (n s : ℕ) :
    Nat.clog 2 (100 * n) ≤ sourcePrecision n s :=
  (sourcePrecision_admissible n s).2.1

/-- The target precision is at least the source precision. -/
theorem sourcePrecision_le_targetPrecision (n s : ℕ) :
    sourcePrecision n s ≤ targetPrecision n s := by
  unfold targetPrecision
  omega

end Sandwich
