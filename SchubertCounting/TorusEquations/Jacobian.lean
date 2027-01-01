module

public import SchubertCounting.TorusEquations.Count
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Jacobian of a monomial system

The system `x ^ P = c` on a torus is written as the polynomial system
`binomial P c i = x ^ (P⁺ i) - c i * x ^ (P⁻ i)`, where `P⁺` and `P⁻` are the positive and
negative parts of `P`, so that `P = P⁺ - P⁻`. On the torus its zeros are exactly the solutions
of `x ^ P = c` (`eval_binomial_eq_zero_iff`).

At every zero `x` the logarithmic Jacobian is `P` up to invertible row scalings:
`x j * ∂ (binomial P c i) / ∂ x j = P i j * u i`, with `u i = x ^ (P⁺ i)`
(`mul_eval_pderiv_binomial`). In matrix form the Jacobian is
`diagonal u * P * diagonal x⁻¹` (`jacobian_eq`), so that it is invertible when `det P ≠ 0` in
characteristic zero.
-/

@[expose] public section

namespace TorusEquations

open MvPolynomial

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype n]

/-- The exponent vector of the positive part of row `i` of `P`. -/
noncomputable def posExp (P : Matrix m n ℤ) (i : m) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (P i j).toNat

/-- The exponent vector of the negative part of row `i` of `P`. -/
noncomputable def negExp (P : Matrix m n ℤ) (i : m) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (-P i j).toNat

/-- The polynomial `x ^ (P⁺ i) - c i * x ^ (P⁻ i)` of the `i`th equation of `x ^ P = c`. -/
noncomputable def binomial (P : Matrix m n ℤ) (c : m → R) (i : m) : MvPolynomial n R :=
  monomial (posExp P i) 1 - monomial (negExp P i) (c i)

omit [Fintype n] in
/-- Euler's identity for a monomial: `X j * ∂ (monomial s a) / ∂ X j = s j * monomial s a`. -/
theorem X_mul_pderiv_monomial (j : n) (s : n →₀ ℕ) (a : R) :
    X j * pderiv j (monomial s a) = monomial s (a * s j) := by
  rw [pderiv_monomial]
  by_cases h : s j = 0
  · simp [h]
  · rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
    exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)

/-- The value of a monomial with exponent vector given by a function. -/
theorem eval_monomial_equivFun (x : n → R) (e : n → ℕ) (a : R) :
    eval x (monomial (Finsupp.equivFunOnFinite.symm e) a) = a * ∏ j, x j ^ e j := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

/-- The value of the leading monomial `x ^ (P⁺ i)` of the `i`th equation. -/
theorem eval_posExp (P : Matrix m n ℤ) (i : m) (x : n → R) :
    eval x (monomial (posExp P i) (1 : R)) = ∏ j, x j ^ (P i j).toNat := by
  rw [posExp, eval_monomial_equivFun, one_mul]

/-- On the torus, the zeros of `binomial P c i` are the solutions of `(x ^ P) i = c i`. -/
theorem eval_binomial_eq_zero_iff {K : Type*} [Field K] (P : Matrix m n ℤ) (c : m → Kˣ)
    (x : n → Kˣ) (i : m) :
    eval (fun j => (x j : K)) (binomial P (fun i => (c i : K)) i) = 0 ↔
      monomialMap P x i = c i := by
  have hm : monomialMap P x i =
      (∏ j, x j ^ (P i j).toNat) / ∏ j, x j ^ (-P i j).toNat := by
    rw [monomialMap_apply, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_neg, ← zpow_add,
      ← sub_eq_add_neg, Int.toNat_sub_toNat_neg]
  rw [binomial, map_sub, sub_eq_zero, posExp, negExp, eval_monomial_equivFun,
    eval_monomial_equivFun, one_mul, hm, div_eq_iff_eq_mul, ← Units.val_inj, Units.val_mul]
  simp [Units.coe_prod]

/-- **Logarithmic Jacobian.** At a zero `x` of the `i`th equation,
`x j * ∂ (binomial P c i) / ∂ x j = P i j * x ^ (P⁺ i)`. -/
theorem mul_eval_pderiv_binomial (P : Matrix m n ℤ) (c : m → R) (i : m) (j : n) (x : n → R)
    (hx : eval x (binomial P c i) = 0) :
    x j * eval x (pderiv j (binomial P c i)) =
      (P i j : R) * eval x (monomial (posExp P i) (1 : R)) := by
  have hX : x j * eval x (pderiv j (binomial P c i)) =
      eval x (X j * pderiv j (binomial P c i)) := by simp
  rw [hX, binomial, map_sub, mul_sub, X_mul_pderiv_monomial, X_mul_pderiv_monomial, map_sub]
  have hsol : eval x (monomial (posExp P i) (1 : R)) =
      eval x (monomial (negExp P i) (c i)) := by
    rw [binomial, map_sub, sub_eq_zero] at hx
    exact hx
  have hpos : eval x (monomial (posExp P i) (1 * ((posExp P i) j : R))) =
      ((P i j).toNat : R) * eval x (monomial (posExp P i) (1 : R)) := by
    rw [eval_monomial, eval_monomial]; simp [posExp]
  have hneg : eval x (monomial (negExp P i) (c i * ((negExp P i) j : R))) =
      ((-P i j).toNat : R) * eval x (monomial (negExp P i) (c i)) := by
    rw [eval_monomial, eval_monomial]; simp [negExp]; ring
  rw [hpos, hneg, ← hsol, ← sub_mul]
  congr 1
  have h := congrArg (Int.cast : ℤ → R) (Int.toNat_sub_toNat_neg (P i j))
  push_cast at h
  exact h

variable [Fintype m] [DecidableEq m] [DecidableEq n]

/-- The Jacobian matrix `(∂ (binomial P c i) / ∂ x j)(x)` of the system `x ^ P = c`. -/
noncomputable def jacobian (P : Matrix m n ℤ) (c : m → R) (x : n → R) : Matrix m n R :=
  Matrix.of fun i j => eval x (pderiv j (binomial P c i))

/-- At a zero of the system with invertible coordinates, the Jacobian is
`diagonal (x ^ P⁺) * P * diagonal x⁻¹`: the logarithmic Jacobian is `P` up to the invertible row
scalings by the units `x ^ (P⁺ i)`. -/
theorem jacobian_eq {K : Type*} [Field K] (P : Matrix m n ℤ) (c : m → K) (x : n → K)
    (hx0 : ∀ j, x j ≠ 0) (hx : ∀ i, eval x (binomial P c i) = 0) :
    jacobian P c x = Matrix.diagonal (fun i => eval x (monomial (posExp P i) (1 : K))) *
      P.map (Int.cast : ℤ → K) * Matrix.diagonal (fun j => (x j)⁻¹) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, jacobian, Matrix.of_apply]
  have h := mul_eval_pderiv_binomial P c i j x (hx i)
  rw [mul_comm (eval x _), ← h, mul_comm (x j), mul_assoc, mul_inv_cancel₀ (hx0 j), mul_one]

end TorusEquations
