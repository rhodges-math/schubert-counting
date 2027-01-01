module

public import SchubertCounting.Paper.CountingGaussTransferWeight

/-!
# Weighted Gauss values of fractions

The weighted Gauss valuation extends to the rational function field. A
quotient has value the difference of the values of its numerator and
denominator.
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {K Γ σ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Fintype σ]
variable (v : AddValuation K (WithTop Γ)) (ω : (σ →₀ ℕ) →+ Γ)

/-- Nonzero divisors of the polynomial ring lie outside the support of the weighted Gauss
valuation. -/
theorem weighted_nonZeroDivisors :
    nonZeroDivisors (MvPolynomial σ K) ≤
      (AddValuation.toValuation (weightedGaussVal v ω)).supp.primeCompl := by
  intro f hf hzero
  obtain ⟨m, hm, he⟩ := exists_weightedGauss_eq v ω (nonZeroDivisors.ne_zero hf)
  change weightedGaussVal v ω f = ⊤ at hzero
  rw [weightedGaussVal_apply, he] at hzero
  exact (mem_support_iff.mp hm) ((weightedTerm_eq_top v ω).mp hzero)

/-- The weighted Gauss valuation on the field of rational functions. -/
noncomputable def weightedGaussFrac : AddValuation (FractionRing (MvPolynomial σ K)) (WithTop Γ) :=
  AddValuation.ofValuation <| Valuation.extendToLocalization
    (AddValuation.toValuation (weightedGaussVal v ω))
    (weighted_nonZeroDivisors v ω) (FractionRing (MvPolynomial σ K))

/-- The valuation on a quotient is the difference of the weighted polynomial values. -/
theorem weightedGaussFrac_mk' (N : MvPolynomial σ K)
    (D : nonZeroDivisors (MvPolynomial σ K)) :
    weightedGaussFrac v ω (IsLocalization.mk' (FractionRing (MvPolynomial σ K)) N D) =
      weightedGauss v ω N - weightedGauss v ω (D : MvPolynomial σ K) := by
  have h := Valuation.extendToLocalization_mk' (AddValuation.toValuation
    (weightedGaussVal v ω)) (weighted_nonZeroDivisors v ω) (FractionRing (MvPolynomial σ K)) N D
  exact h.trans (by rw [sub_eq_add_neg]; rfl)

/-- The rational function valuation agrees with the weighted polynomial value. -/
theorem weightedGaussFrac_algebraMap (f : MvPolynomial σ K) :
    weightedGaussFrac v ω (algebraMap _ (FractionRing (MvPolynomial σ K)) f) =
      weightedGauss v ω f := by
  have h := weightedGaussFrac_mk' v ω f 1
  have hOne : weightedGauss v ω (1 : MvPolynomial σ K) = 0 :=
    (weightedGaussVal_apply v ω 1).symm.trans (AddValuation.map_one _)
  rwa [IsLocalization.mk'_one, OneMemClass.coe_one, hOne, sub_zero] at h

end Counting
