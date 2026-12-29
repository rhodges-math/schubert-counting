import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Matrix.Mul

/-!
# First-order Taylor expansion modulo an ideal

For a polynomial `P` in finitely many variables over a commutative ring and a perturbation `h`
with entries in an ideal `I`, the value `P (y + h)` agrees with `P y` modulo `I`, and with
`P y + ∑ⱼ (∂ⱼ P)(y) hⱼ` modulo `I ^ 2`. This is the estimate behind the degree recursion of
the lifting of solutions over power series rings.
-/

namespace SeriesFields

open MvPolynomial

variable {σ A : Type*} [CommRing A]

/-- The Jacobian matrix `(∂ⱼ Fᵢ)(x)` of a square polynomial system at a point. -/
noncomputable def jacobianAt (F : σ → MvPolynomial σ A) (x : σ → A) : Matrix σ σ A :=
  Matrix.of fun i j => eval x (pderiv j (F i))

/-- The entries of the Jacobian matrix are the partial derivatives at `x`. -/
theorem jacobianAt_apply (F : σ → MvPolynomial σ A) (x : σ → A) (i j : σ) :
    jacobianAt F x i j = eval x (pderiv j (F i)) := rfl

/-- A perturbation with entries in an ideal changes the value of a polynomial by an element of
the ideal. -/
theorem eval_add_sub_mem (I : Ideal A) (P : MvPolynomial σ A) (y h : σ → A)
    (hh : ∀ i, h i ∈ I) : eval (y + h) P - eval y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval (y + h) (p + q) - eval y (p + q) =
        (eval (y + h) p - eval y p) + (eval (y + h) q - eval y q) := by
      simp only [map_add]; ring
    rw [e]; exact I.add_mem hp hq
  | mul_X p i hp =>
    have e : eval (y + h) (p * X i) - eval y (p * X i) =
        (eval (y + h) p - eval y p) * (y i + h i) + eval y p * h i := by
      simp only [map_mul, eval_X, Pi.add_apply]; ring
    rw [e]; exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hh i))

variable [Fintype σ]

/-- First-order Taylor expansion: modulo `I ^ 2`, the value at `y + h` is the value at `y` plus
the Jacobian applied to `h`, when the entries of `h` lie in `I`. -/
theorem eval_add_sub_sub_mem (I : Ideal A) (P : MvPolynomial σ A) (y h : σ → A)
    (hh : ∀ i, h i ∈ I) :
    eval (y + h) P - eval y P - ∑ j, eval y (pderiv j P) * h j ∈ I ^ 2 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval (y + h) (p + q) - eval y (p + q) - ∑ j, eval y (pderiv j (p + q)) * h j =
        (eval (y + h) p - eval y p - ∑ j, eval y (pderiv j p) * h j) +
        (eval (y + h) q - eval y q - ∑ j, eval y (pderiv j q) * h j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hs : ∑ j, eval y (pderiv j (p * X i)) * h j =
        (∑ j, eval y (pderiv j p) * h j) * y i + eval y p * h i := by
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
    have e : eval (y + h) (p * X i) - eval y (p * X i) - ∑ j, eval y (pderiv j (p * X i)) * h j =
        (eval (y + h) p - eval y p - ∑ j, eval y (pderiv j p) * h j) * y i +
        (eval (y + h) p - eval y p) * h i := by
      rw [hs]; simp only [map_mul, eval_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (eval_add_sub_mem I p y h hh) (hh i)

end SeriesFields
