module

public import SchubertCounting.Paper.CountingPerturbTaylor
public import SchubertCounting.Paper.CountingPerturbEquivariantConj

/-! # Rational functions regular at `0`

The bound on the prefix fractions treats the blocks along the family `g(b)` both as rational
functions in the entries of `b` (for the Gauss valuation and equivariant rational matrices) and as
Taylor series at `0` (for the statements on Taylor coefficients). Both readings come from one
ring: the localization `RegRing σ K` of the polynomials at those with nonzero constant term
(`regSub`), the rational functions regular at `0`. It maps to the power series (`toSeries`, the
Taylor expansion, injective) and to the rational functions (`toFrac`, injective). The
Taylor–Gauss bridge then reads: for `x · D = N` with `N`, `D` polynomials, `D` integral of
constant term `1`, the Taylor expansion of `x` is integral iff `x` has nonnegative Gauss value
(`toSeries_mem_iff_gaussValFrac`).
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {σ K : Type*} [Field K]

variable (σ K) in
/-- The polynomials with nonzero constant term. -/
noncomputable def regSub : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors K).comap MvPolynomial.constantCoeff

/-- A polynomial is regular at `0` iff its constant term is nonzero. -/
theorem mem_regSub {p : MvPolynomial σ K} : p ∈ regSub σ K ↔ p.coeff 0 ≠ 0 := by
  rw [regSub, Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero,
    MvPolynomial.constantCoeff_eq]

/-- Polynomials regular at `0` are nonzero divisors. -/
theorem regSub_le : regSub σ K ≤ nonZeroDivisors (MvPolynomial σ K) := fun p hp =>
  mem_nonZeroDivisors_of_ne_zero fun h0 => by
    rw [mem_regSub, h0] at hp
    exact hp (by simp)

variable (σ K) in
/-- **The rational functions regular at `0`.** -/
abbrev RegRing : Type _ := Localization (regSub σ K)

/-- A polynomial regular at `0` is a unit among the power series. -/
theorem isUnit_coe_of_mem {p : MvPolynomial σ K} (hp : p ∈ regSub σ K) :
    IsUnit (MvPolynomial.coeToMvPowerSeries.ringHom p : MvPowerSeries σ K) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    constCoeff_coe_poly, isUnit_iff_ne_zero]
  exact mem_regSub.1 hp

/-- **The Taylor expansion at `0`** of a rational function regular at `0`. -/
noncomputable def toSeries : RegRing σ K →+* MvPowerSeries σ K :=
  IsLocalization.lift (M := regSub σ K) (g := MvPolynomial.coeToMvPowerSeries.ringHom)
    fun y => isUnit_coe_of_mem y.2

/-- **The rational function** of an element of `RegRing σ K`. -/
noncomputable def toFrac : RegRing σ K →+* FractionRing (MvPolynomial σ K) :=
  IsLocalization.lift (M := regSub σ K)
    (g := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) fun y =>
      IsLocalization.map_units _ (⟨y.1, regSub_le y.2⟩ : nonZeroDivisors (MvPolynomial σ K))

/-- The Taylor expansion of a polynomial is the polynomial. -/
@[simp]
theorem toSeries_algebraMap (p : MvPolynomial σ K) :
    toSeries (algebraMap (MvPolynomial σ K) (RegRing σ K) p) = (p : MvPowerSeries σ K) :=
  IsLocalization.lift_eq _ p

/-- The rational function of a polynomial is the polynomial. -/
@[simp]
theorem toFrac_algebraMap (p : MvPolynomial σ K) :
    toFrac (algebraMap (MvPolynomial σ K) (RegRing σ K) p) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p :=
  IsLocalization.lift_eq _ p

/-- Polynomials embed in the rational functions regular at `0`. -/
theorem algebraMap_reg_injective :
    Function.Injective (algebraMap (MvPolynomial σ K) (RegRing σ K)) :=
  IsLocalization.injective _ regSub_le

/-- A presentation `x · D = N` gives the Taylor expansion `N · D⁻¹`. -/
theorem toSeries_eq_taylor {x : RegRing σ K} {N D : MvPolynomial σ K} (hD0 : D.coeff 0 ≠ 0)
    (hx : x * algebraMap _ _ D = algebraMap _ _ N) : toSeries x = taylorSeries N D := by
  have e := congrArg toSeries hx
  rw [map_mul, toSeries_algebraMap, toSeries_algebraMap] at e
  rw [taylorSeries, ← e, mul_assoc, MvPowerSeries.mul_inv_cancel _
    (by rwa [constCoeff_coe_poly]), mul_one]

/-- A presentation `x · D = N` gives the rational function `N / D`. -/
theorem toFrac_eq_mk' {x : RegRing σ K} {N D : MvPolynomial σ K}
    (hD : D ∈ nonZeroDivisors (MvPolynomial σ K))
    (hx : x * algebraMap _ _ D = algebraMap _ _ N) :
    toFrac x = IsLocalization.mk' (FractionRing (MvPolynomial σ K)) N ⟨D, hD⟩ := by
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have e := congrArg toFrac hx
  rwa [map_mul, toFrac_algebraMap, toFrac_algebraMap] at e

/-- **The Taylor–Gauss bridge on `RegRing`**: if `x · D = N` with `D` integral of constant
term `1`, the Taylor expansion of `x` is integral iff `x` has nonnegative Gauss value. -/
theorem toSeries_mem_iff_gaussValFrac [Fintype σ] {Γ₀ : Type*}
    [LinearOrderedAddCommGroupWithTop Γ₀] {v : AddValuation K Γ₀} {x : RegRing σ K}
    {N D : MvPolynomial σ K} (hD : 0 ≤ gaussVal v D) (hD0 : D.coeff 0 = 1)
    (hx : x * algebraMap _ _ D = algebraMap _ _ N) :
    toSeries x ∈ intSeries v σ ↔ 0 ≤ gaussValFrac σ v (toFrac x) := by
  rw [toSeries_eq_taylor (by rw [hD0]; exact one_ne_zero) hx,
    toFrac_eq_mk' (mem_nonZeroDivisors_of_coeff_zero hD0) hx]
  exact taylor_mem_iff_gaussValFrac hD hD0

end Counting
