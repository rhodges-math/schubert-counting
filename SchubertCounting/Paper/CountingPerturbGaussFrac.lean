module

public import SchubertCounting.Paper.CountingPerturbGauss
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Gauss valuation on rational functions

The resulting Gauss valuation takes the least coefficient value on a polynomial and the
difference of the two values on a quotient. The Gauss valuation of `CountingPerturbGauss`
extends to the field of rational functions `K(b) = FractionRing (MvPolynomial σ K)`
(`gaussValFrac`), with `ν(N / D) = ν N - ν D` (`gaussValFrac_mk'`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Fintype σ]
variable (v : AddValuation K Γ₀)

/-- Nonzero polynomials have finite Gauss value. -/
theorem gaussVal_ne_top {f : MvPolynomial σ K} (hf : f ≠ 0) : gaussVal v f ≠ ⊤ := by
  rw [gaussVal_apply]; exact fun h => hf (gaussFun_eq_top_iff.1 h)

/-- Nonzero divisors have Gauss value different from `⊤`, so the Gauss valuation extends to
fractions. -/
theorem nonZeroDivisors_le_primeCompl :
    nonZeroDivisors (MvPolynomial σ K) ≤
      (AddValuation.toValuation (gaussVal v)).supp.primeCompl := fun f hf hsupp => by
  have h0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  exact gaussVal_ne_top v h0 hsupp

variable (σ) in
/-- **The Gauss valuation on rational functions** in the variables `σ` over `K`. -/
noncomputable def gaussValFrac : AddValuation (FractionRing (MvPolynomial σ K)) Γ₀ :=
  AddValuation.ofValuation <| Valuation.extendToLocalization (AddValuation.toValuation
    (gaussVal v)) (nonZeroDivisors_le_primeCompl (σ := σ) v) (FractionRing (MvPolynomial σ K))

/-- **The value of a quotient is the difference of the values.** -/
theorem gaussValFrac_mk' (N : MvPolynomial σ K) (D : nonZeroDivisors (MvPolynomial σ K)) :
    gaussValFrac σ v (IsLocalization.mk' (FractionRing (MvPolynomial σ K)) N D) =
      gaussVal v N - gaussVal v (D : MvPolynomial σ K) := by
  have := Valuation.extendToLocalization_mk' (AddValuation.toValuation (gaussVal v))
    (nonZeroDivisors_le_primeCompl v) (FractionRing (MvPolynomial σ K)) N D
  exact this.trans (by rw [sub_eq_add_neg]; rfl)

/-- On polynomials the extension is the Gauss valuation. -/
theorem gaussValFrac_algebraMap (f : MvPolynomial σ K) :
    gaussValFrac σ v (algebraMap _ (FractionRing (MvPolynomial σ K)) f) = gaussVal v f := by
  have := gaussValFrac_mk' v f 1
  rwa [IsLocalization.mk'_one, OneMemClass.coe_one, AddValuation.map_one, sub_zero] at this

end Counting
