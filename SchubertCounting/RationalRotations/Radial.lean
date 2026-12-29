import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational radial functions and their derivatives

The radial functions `(1-r^2)/(1+r^2)` and `2r/(1+r^2)` have rational first and second
derivatives. Over the reals their denominators are positive, and the rational formulas compute
the derivatives at every rational argument without approximation.
-/

namespace RationalRotations

/-- The diagonal radial function `(1-r^2)/(1+r^2)`. -/
def radialA {K : Type*} [Field K] (r : K) : K := (1 - r ^ 2) / (1 + r ^ 2)

/-- The off-diagonal radial function `2r/(1+r^2)`. -/
def radialU {K : Type*} [Field K] (r : K) : K := 2 * r / (1 + r ^ 2)

/-- The rational first-derivative formula for the diagonal radial function. -/
def radialADeriv {K : Type*} [Field K] (r : K) : K := -4 * r / (1 + r ^ 2) ^ 2

/-- The rational first-derivative formula for the off-diagonal radial function. -/
def radialUDeriv {K : Type*} [Field K] (r : K) : K := 2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2

/-- The rational second-derivative formula for the diagonal radial function. -/
def radialASecond {K : Type*} [Field K] (r : K) : K :=
  4 * (3 * r ^ 2 - 1) / (1 + r ^ 2) ^ 3

/-- The rational second-derivative formula for the off-diagonal radial function. -/
def radialUSecond {K : Type*} [Field K] (r : K) : K :=
  4 * r * (r ^ 2 - 3) / (1 + r ^ 2) ^ 3

/-- The radial denominator is positive at every real argument. -/
theorem radial_denominator_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

/-- Twice the radial argument's absolute value is bounded by its quadratic denominator. -/
theorem two_abs_le_denominator (r : ℝ) : 2 * |r| ≤ 1 + r ^ 2 := by
  nlinarith [sq_nonneg (|r| - 1), sq_abs r]

/-- The numerator of the diagonal radial function is bounded by its denominator. -/
theorem radial_numerator_abs_le (r : ℝ) : |1 - r ^ 2| ≤ 1 + r ^ 2 := by
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

/-- The quadratic radial denominator is at most its square. -/
theorem radial_denominator_le_sq (r : ℝ) : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ 2 := by
  have h := pow_le_pow_right₀ (by nlinarith [sq_nonneg r] : (1 : ℝ) ≤ 1 + r ^ 2)
    (by decide : 1 ≤ 2)
  simpa only [pow_one] using h

/-- The square of the radial denominator is at most its cube. -/
theorem radial_denominator_sq_le_cube (r : ℝ) : (1 + r ^ 2) ^ 2 ≤ (1 + r ^ 2) ^ 3 :=
  pow_le_pow_right₀ (by nlinarith [sq_nonneg r]) (by decide)

end RationalRotations
