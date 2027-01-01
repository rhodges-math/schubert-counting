module

public import SchubertCounting.Paper.CountingCentralMultivarGauss
public import SchubertCounting.Paper.CountingGaussTransferCommFraction

/-! Over a field the Ore central fractions agree with ordinary rational
functions, and the two Gauss value definitions agree. -/

@[expose] public section

namespace Counting.GaussSeries

open CentralMultivar SkewFields

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "P" => MvPolynomial ι F
local notation "RF" => FractionRing (MvPolynomial ι F)

/-- Realize a central fraction with commutative coefficients as an
ordinary rational function. -/
noncomputable def ordinaryCentralFraction : Frac F ι →+* RF :=
  lift (algebraMap P RF) fun _ h => isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective P RF)).mpr h)

/-- On polynomials, the ordinary rational function of a central fraction is the polynomial itself.
-/
@[simp] theorem ordinaryCentralFraction_ofPoly (p : P) :
    ordinaryCentralFraction (ofPoly p) = algebraMap P RF p :=
  lift_ofPoly _ _ _

variable [LinearOrder ι] [WellFoundedLT ι]

/-- The refined series embeddings of the two kinds of commutative fraction agree. -/
theorem commFractionSeries_ordinaryCentralFrac (w : (ι →₀ ℕ) →+ ℝ) (x : Frac F ι) :
    commFractionSeries w (ordinaryCentralFraction x) = fractionSeries w x := by
  obtain ⟨p, q, hq, h⟩ := exists_clear_left x
  have hq₀ := (ofPoly_injective (D := F) (ι := ι)).ne hq
  have hx : x = (ofPoly q)⁻¹ * ofPoly p := by
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (show ofPoly q ≠ 0 by simpa using hq₀), one_mul]
  rw [hx, map_mul, map_inv₀, ordinaryCentralFraction_ofPoly, ordinaryCentralFraction_ofPoly,
    map_mul, map_inv₀, commFractionSeries_algebraMap, commFractionSeries_algebraMap,
    map_mul, map_inv₀, fractionSeries_ofPoly, fractionSeries_ofPoly]

end Counting.GaussSeries
