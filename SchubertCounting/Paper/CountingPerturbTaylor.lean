module

public import SchubertCounting.Paper.CountingPerturbGaussFrac
public import SchubertCounting.Paper.CountingPerturbMatchingInv

/-! # Taylor coefficients and the Gauss valuation

For a rational function `f = N / D` in the variables `σ` over a valued field `K`, with `D` of
nonzero constant term, `taylorSeries N D = N · D⁻¹` is its Taylor expansion at `0`; it does not
depend on the presentation. Integral Taylor coefficients do not by
themselves give Gauss integrality. The bridge is a denominator `D` that is integral
with constant term `1`: then `N / D` has integral Taylor coefficients if and only if `N` is
integral, if and only if `N / D` has nonnegative Gauss value (`taylor_mem_iff_gaussVal`,
`taylor_mem_iff_gaussValFrac`). If moreover `N` has constant term `1`, then `N / D` is a Gauss
unit (`gaussValFrac_eq_zero_of_taylor`): multiply each integral Taylor series by its
denominator `D_{ℓ,I}`; the resulting numerator is integral and has constant term one, so both
polynomials are Gauss units.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀}

/-- The constant coefficient of a polynomial viewed as a power series. -/
theorem constCoeff_coe_poly (f : MvPolynomial σ K) :
    constantCoeff (f : MvPowerSeries σ K) = f.coeff 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]

/-- The Taylor expansion at `0` of `N / D` (meaningful when `D` has nonzero constant term). -/
noncomputable def taylorSeries (N D : MvPolynomial σ K) : MvPowerSeries σ K :=
  (N : MvPowerSeries σ K) * (D : MvPowerSeries σ K)⁻¹

/-- The Taylor expansion times the denominator is the numerator. -/
theorem taylorSeries_mul {N D : MvPolynomial σ K} (hD : D.coeff 0 ≠ 0) :
    taylorSeries N D * D = N := by
  rw [taylorSeries, mul_assoc,
    MvPowerSeries.inv_mul_cancel _ (by rwa [constCoeff_coe_poly]), mul_one]

variable [Fintype σ]

/-- A polynomial has integral coefficients iff its Gauss value is nonnegative. -/
theorem coe_mem_intSeries_iff (f : MvPolynomial σ K) :
    (f : MvPowerSeries σ K) ∈ intSeries v σ ↔ 0 ≤ gaussVal v f := by
  rw [mem_intSeries, gaussVal_apply, le_gaussFun_iff]
  simp only [MvPolynomial.coeff_coe]

/-- An integral polynomial with constant term `1` has Gauss value `0`. -/
theorem gaussVal_eq_zero_of_coeff_zero {D : MvPolynomial σ K} (hD : 0 ≤ gaussVal v D)
    (hD0 : D.coeff 0 = 1) : gaussVal v D = 0 := by
  refine le_antisymm ?_ hD
  have := gaussFun_le_coeff (v := v) D 0
  rwa [hD0, AddValuation.map_one] at this

/-- **Taylor–Gauss bridge.** For `D` integral with constant term `1`, the Taylor expansion of
`N / D` is integral iff `N` is integral. -/
theorem taylor_mem_iff_gaussVal {N D : MvPolynomial σ K} (hD : 0 ≤ gaussVal v D)
    (hD0 : D.coeff 0 = 1) : taylorSeries N D ∈ intSeries v σ ↔ 0 ≤ gaussVal v N := by
  rw [← coe_mem_intSeries_iff]
  have hDs := (coe_mem_intSeries_iff (v := v) D).2 hD
  constructor
  · intro hT
    rw [← taylorSeries_mul (N := N) (by rw [hD0]; exact one_ne_zero)]
    exact (intSeries v σ).mul_mem hT hDs
  · intro hN
    exact (intSeries v σ).mul_mem hN (inv_mem_intSeries hDs
      (by rw [constCoeff_coe_poly, hD0, AddValuation.map_one]))

omit [Fintype σ] in
/-- A polynomial with constant term `1` is a nonzero divisor. -/
theorem mem_nonZeroDivisors_of_coeff_zero {D : MvPolynomial σ K} (hD0 : D.coeff 0 = 1) :
    D ∈ nonZeroDivisors (MvPolynomial σ K) :=
  mem_nonZeroDivisors_of_ne_zero fun h => by simp [h] at hD0

/-- **Taylor–Gauss bridge, rational form.** For `D` integral with constant term `1`, the Taylor
expansion of `N / D` is integral iff `N / D` has nonnegative Gauss value. -/
theorem taylor_mem_iff_gaussValFrac {N D : MvPolynomial σ K} (hD : 0 ≤ gaussVal v D)
    (hD0 : D.coeff 0 = 1) :
    taylorSeries N D ∈ intSeries v σ ↔
      0 ≤ gaussValFrac σ v (IsLocalization.mk' (FractionRing (MvPolynomial σ K)) N
        ⟨D, mem_nonZeroDivisors_of_coeff_zero hD0⟩) := by
  rw [taylor_mem_iff_gaussVal hD hD0, gaussValFrac_mk', Subtype.coe_mk,
    gaussVal_eq_zero_of_coeff_zero hD hD0, sub_zero]

/-- **Gauss units from integral Taylor coefficients**: if `D` is
integral with constant term `1`, `N` has constant term `1`, and `N / D` has integral Taylor
coefficients, then `N / D` has Gauss value `0`. -/
theorem gaussValFrac_eq_zero_of_taylor {N D : MvPolynomial σ K} (hD : 0 ≤ gaussVal v D)
    (hD0 : D.coeff 0 = 1) (hN0 : N.coeff 0 = 1) (hT : taylorSeries N D ∈ intSeries v σ) :
    gaussValFrac σ v (IsLocalization.mk' (FractionRing (MvPolynomial σ K)) N
      ⟨D, mem_nonZeroDivisors_of_coeff_zero hD0⟩) = 0 := by
  have hN := (taylor_mem_iff_gaussVal hD hD0).1 hT
  rw [gaussValFrac_mk', Subtype.coe_mk, gaussVal_eq_zero_of_coeff_zero hD hD0,
    gaussVal_eq_zero_of_coeff_zero hN hN0, sub_zero]

end Counting
