module

public import SchubertCounting.Paper.CountingGaussTransferWeight
public import SchubertCounting.Paper.CountingTensorGaussCost
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Value-preserving substitutions of central coordinates

A substitution whose generators have at least their assigned values cannot
decrease a polynomial's Gauss value. Applying the same calculation to an
inverse substitution proves preservation. This includes translating the
cost-zero generic coordinates by the identity matrix.
-/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial
open scoped BigOperators

variable {K Γ σ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [Fintype σ]

/-- A constant retains the value of its coefficient. -/
theorem weightedGaussVal_C (ν : AddValuation K (WithTop Γ)) (w : (σ →₀ ℕ) →+ Γ) (c : K) :
    weightedGaussVal ν w (C c) = ν c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  rw [weightedGaussVal_apply, weightedGauss, support_C, ite_eq_right hc, Finset.inf_singleton,
    weightedTerm, coeff_C, ite_eq_left rfl, map_zero, WithTop.coe_zero, add_zero]

/-- A degree-one monomial has the assigned weight. -/
theorem weightedGaussVal_X (ν : AddValuation K (WithTop Γ)) (w : σ → Γ) (i : σ) :
    weightedGaussVal ν (gaussCosts w) (X i) = ↑(w i) := by
  classical
  rw [weightedGaussVal_apply, weightedGauss, support_X, Finset.inf_singleton,
    weightedTerm, coeff_X_same, ν.map_one, zero_add, gaussCosts_single, one_nsmul]

private theorem addValuation_finset_prod {A α : Type*} [CommRing A]
    (ν : AddValuation A (WithTop Γ)) (s : Finset α) (f : α → A) :
    ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ν.map_mul, ih]

/-- Evaluating at polynomials of at least the assigned generator values
cannot decrease the Gauss value. -/
theorem weightedGaussVal_le_aeval (ν : AddValuation K (WithTop Γ)) (w : σ → Γ)
    (q : σ → MvPolynomial σ K)
    (hq : ∀ i, (w i : WithTop Γ) ≤ weightedGaussVal ν (gaussCosts w) (q i))
    (p : MvPolynomial σ K) :
    weightedGaussVal ν (gaussCosts w) p ≤
        weightedGaussVal ν (gaussCosts w) (MvPolynomial.aeval q p) := by
  let v := weightedGaussVal ν (gaussCosts w)
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  apply v.map_le_sum
  intro m _
  have hterm := weightedGauss_le_term ν (gaussCosts w) p m
  apply hterm.trans
  rw [aeval_monomial, AddValuation.map_mul, MvPolynomial.algebraMap_eq, weightedGaussVal_C,
    Finsupp.prod, addValuation_finset_prod, weightedTerm]
  rw [show gaussCosts w m = ∑ i ∈ m.support, m i • w i by
    rw [gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum]
    rfl, WithTop.coe_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [AddValuation.map_pow, WithTop.coe_nsmul]
  exact nsmul_le_nsmul_right (hq i) (m i)

/-- An inverse pair of nondecreasing substitutions preserves all Gauss values. -/
theorem weightedGaussVal_aeval_eq (ν : AddValuation K (WithTop Γ)) (w : σ → Γ)
    (q r : σ → MvPolynomial σ K)
    (hq : ∀ i, (w i : WithTop Γ) ≤ weightedGaussVal ν (gaussCosts w) (q i))
    (hr : ∀ i, (w i : WithTop Γ) ≤ weightedGaussVal ν (gaussCosts w) (r i))
    (he : Function.LeftInverse (MvPolynomial.aeval r) (MvPolynomial.aeval q))
    (p : MvPolynomial σ K) :
    weightedGaussVal ν (gaussCosts w) (MvPolynomial.aeval q p) =
        weightedGaussVal ν (gaussCosts w) p := by
  apply le_antisymm _ (weightedGaussVal_le_aeval ν w q hq p)
  have h := weightedGaussVal_le_aeval ν w r hr (MvPolynomial.aeval q p)
  rwa [he] at h

/-- Translating marked zero-cost coordinates by constants of nonnegative
value preserves the weighted Gauss valuation. -/
theorem weightedGaussVal_translate_zero_cost (ν : AddValuation K (WithTop Γ))
    (w : σ → Γ) (b : σ → K) (hb : ∀ i, (w i : WithTop Γ) ≤ ν (b i))
    (p : MvPolynomial σ K) :
    weightedGaussVal ν (gaussCosts w)
      (MvPolynomial.aeval (fun i => X i + C (b i)) p) = weightedGaussVal ν (gaussCosts w) p := by
  let q (i : σ) : MvPolynomial σ K := X i + C (b i)
  let r (i : σ) : MvPolynomial σ K := X i - C (b i)
  let v := weightedGaussVal ν (gaussCosts w)
  have hq (i) : (w i : WithTop Γ) ≤ v (q i) := by
    refine (le_min ?_ ?_).trans (v.map_add _ _)
    · rw [show v (X i) = ↑(w i) from weightedGaussVal_X ν w i]
    · rw [show v (C (b i)) = ν (b i) from weightedGaussVal_C ν _ _]
      exact hb i
  have hr (i) : (w i : WithTop Γ) ≤ v (r i) := by
    refine (le_min ?_ ?_).trans (v.map_sub _ _)
    · rw [show v (X i) = ↑(w i) from weightedGaussVal_X ν w i]
    · rw [show v (C (b i)) = ν (b i) from weightedGaussVal_C ν _ _]
      exact hb i
  have hqr : (MvPolynomial.aeval r).comp (MvPolynomial.aeval q) =
      AlgHom.id K (MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, q, r, map_add, aeval_C, MvPolynomial.algebraMap_eq,
      AlgHom.id_apply, sub_add_cancel]
  exact weightedGaussVal_aeval_eq ν w q r hq hr (fun f => DFunLike.congr_fun hqr f) p

end Counting.GaussSeries
