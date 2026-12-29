import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Coefficientwise operators on Hahn series

For a family of additive maps `φ q : K → K` indexed by the exponents, applying `φ q` to the
coefficient of `t^q` defines an operator on `HahnSeries ℚ K` whose support only shrinks. When
`φ (i + j) (a * b) = φ i a * b + a * φ j b`, the operator satisfies the Leibniz rule. Two cases
give the Euler derivations of the iterated Puiseux fields: `φ q c = q c` (the outer variable,
`t ∂/∂t`) and `φ q c = D c` for a derivation `D` of the coefficients (an inner variable).
-/

namespace SeriesFields

open HahnSeries

variable {K : Type*} [Field K]

/-- The operator applying `φ q` to the coefficient of `t^q`. -/
def twist (φ : ℚ → K →+ K) (x : HahnSeries ℚ K) : HahnSeries ℚ K where
  coeff q := φ q (x.coeff q)
  isPWO_support' := x.isPWO_support.mono fun q hq =>
    (mem_support _ _).2 fun h => hq (by simp only [h, map_zero])

variable (φ : ℚ → K →+ K)

/-- The coefficient of `t^q` of the twisted series is `φ q` of the coefficient. -/
@[simp]
theorem coeff_twist (x : HahnSeries ℚ K) (q : ℚ) : (twist φ x).coeff q = φ q (x.coeff q) := rfl

/-- Twisting does not enlarge the support. -/
theorem support_twist_subset (x : HahnSeries ℚ K) : (twist φ x).support ⊆ x.support := by
  intro q hq
  rw [mem_support] at hq ⊢
  intro h; apply hq; rw [coeff_twist, h, map_zero]

/-- Twisting is additive. -/
theorem twist_add (x y : HahnSeries ℚ K) : twist φ (x + y) = twist φ x + twist φ y := by
  ext q; simp

/-- Twisting a monomial `c t^q` gives `(φ q c) t^q`. -/
theorem twist_single (q : ℚ) (c : K) : twist φ (single q c) = single q (φ q c) := by
  ext r
  by_cases h : r = q
  · subst h; simp
  · simp [coeff_single_of_ne h]

/-- **Leibniz rule** for coefficientwise operators. -/
theorem twist_mul (hφ : ∀ i j a b, φ (i + j) (a * b) = φ i a * b + a * φ j b)
    (x y : HahnSeries ℚ K) : twist φ (x * y) = twist φ x * y + x * twist φ y := by
  ext a
  rw [coeff_twist, coeff_mul, map_sum, coeff_add,
    coeff_mul_left' x.isPWO_support (support_twist_subset φ x),
    coeff_mul_right' y.isPWO_support (support_twist_subset φ y), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_twist, coeff_twist, ← hφ, hij.2.2]

end SeriesFields
