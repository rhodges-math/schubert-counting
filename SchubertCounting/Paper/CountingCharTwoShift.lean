module

public import SchubertCounting.Paper.CountingCharTwoRoot
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Translation around a root of the assigned value

A shift by an element with at least the variable cost preserves the Gauss
valuation. After shifting by a root, all terms have positive variable
degree and the Gauss value tends to infinity with the variable cost.
-/

@[expose] public section

namespace Counting

open Polynomial Set Filter
open scoped Polynomial

variable {K : Type*} [Field K]

/-- Substitute `X + a` for the auxiliary variable. -/
noncomputable def polynomialGaussShift (a : K) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)

/-- The shift fixes constants. -/
@[simp] theorem polynomialGaussShift_C (a b : K) :
    polynomialGaussShift a (Polynomial.C b) = Polynomial.C b := by
  simp [polynomialGaussShift]

/-- The shift sends `X` to `X + a`. -/
@[simp] theorem polynomialGaussShift_X (a : K) :
    polynomialGaussShift a Polynomial.X = Polynomial.X + Polynomial.C a := by
  simp [polynomialGaussShift]

private theorem polynomialGaussShift_neg_comp (a : K) :
    (polynomialGaussShift (-a)).comp (polynomialGaussShift a) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp only [RingHom.comp_apply, polynomialGaussShift_X, map_add, map_neg,
      polynomialGaussShift_C, RingHom.id_apply]
    abel

private theorem polynomialGaussVal_shift_ge (ν : AddValuation K (WithTop ℝ))
    (w : ℝ) (a : K) (ha : (w : WithTop ℝ) ≤ ν a) (p : K[X]) :
    polynomialGaussVal ν w p ≤ polynomialGaussVal ν w (polynomialGaussShift a p) := by
  let v := polynomialGaussVal ν w
  have hX : v Polynomial.X = ↑w := by
    simpa using polynomialGaussVal_X_sub_C ν w (0 : K)
  have hXp : (w : WithTop ℝ) ≤ v (polynomialGaussShift a Polynomial.X) := by
    rw [polynomialGaussShift_X]
    exact (le_min hX.ge (by simpa only [v, polynomialGaussVal_C] using ha)).trans (v.map_add _ _)
  conv_rhs => rw [← Polynomial.sum_monomial_eq p, Polynomial.sum_def, map_sum]
  apply v.map_le_sum
  intro n _
  have hbound := polynomialGaussVal_le_term ν w p n
  apply hbound.trans
  rw [← C_mul_X_pow_eq_monomial, map_mul, polynomialGaussShift_C, map_pow,
    AddValuation.map_mul, AddValuation.map_pow, polynomialGaussVal_C]
  rw [← nsmul_eq_mul, WithTop.coe_nsmul]
  exact add_le_add le_rfl (nsmul_le_nsmul_right hXp n)

/-- The shifted constant term is evaluation at the point of translation. -/
theorem polynomialGaussShift_coeff_zero (a : K) (p : K[X]) :
    (polynomialGaussShift a p).coeff 0 = p.eval a := by
  have he : Polynomial.constantCoeff.comp (polynomialGaussShift a) = Polynomial.evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp [RingHom.comp_apply]
  exact DFunLike.congr_fun he p

/-- A polynomial vanishing at the auxiliary origin has unbounded value
as the variable cost increases. -/
theorem polyGaussVal_eventually_of_coeff_zero (ν : AddValuation K (WithTop ℝ))
    (p : K[X]) (hp : p.coeff 0 = 0) (B : ℝ) :
    ∀ᶠ h : ℝ in atTop, (B : WithTop ℝ) ≤ polynomialGaussVal ν h p := by
  obtain ⟨a, ha⟩ := (Set.finite_range
    (fun j : p.support => val0 ν (p.coeff j.val))).bddBelow
  filter_upwards [eventually_ge_atTop (max 0 (B - a))] with h hh
  rw [le_polynomialGaussVal_iff]
  intro j
  by_cases hj : p.coeff j = 0
  · simp [hj]
  have h₀ : (0 : ℝ) ≤ h := (le_max_left _ _).trans hh
  have hB : B - a ≤ h := (le_max_right _ _).trans hh
  have hj₀ : j ≠ 0 := fun h => hj (h.symm ▸ hp)
  have hj₁ : (1 : ℝ) ≤ j := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj₀)
  have hcoef : a ≤ val0 ν (p.coeff j) :=
    ha (mem_range_self (⟨j, mem_support_iff.mpr hj⟩ : p.support))
  rw [← coe_val0 ν hj, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith [mul_le_mul_of_nonneg_right hj₁ h₀]

end Counting
