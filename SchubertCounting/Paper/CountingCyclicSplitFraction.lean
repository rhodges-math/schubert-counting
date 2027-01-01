module

public import SchubertCounting.Paper.CountingCyclicSplitDet
public import SchubertCounting.Paper.CountingCentralMultivarGauss
public import SchubertCounting.Paper.CountingGaussTransferCommFraction
public import SchubertCounting.Paper.CountingOrderPriceTensorPolynomialSplit

/-! # Realizing central fractions as matrices of ordinary rational functions -/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative MvPolynomial CentralMultivar

noncomputable section

variable {D F c ι : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "P" => MvPolynomial ι F
local notation "RF" => FractionRing (MvPolynomial ι F)
local notation "G" => GaussRefinedGroup ℝ ι
local notation "S" => MNSeries (Multiplicative G) F
local notation "Cost" => ((ι →₀ ℕ) →+ ℝ)

/-- Split polynomial coefficients and regard the entries as ordinary fractions. -/
def splitCentralPolynomial (φ : D →+* Matrix c c F) : Polys D ι →+* Matrix c c RF :=
  (algebraMap P RF).mapMatrix.comp
    (OrderPrice.splitTensorPolynomial.comp (AddMonoidAlgebra.mapRingHom (ι →₀ ℕ) φ))

private theorem splitCentralPolynomial_series (φ : D →+* Matrix c c F) (w : Cost) (p : Polys D ι) :
    (splitCentralPolynomial φ p).map (commFractionSeries w) =
      splitSeriesHom φ (fractionSeries w (ofPoly p)) := by
  rw [fractionSeries_ofPoly]
  let f := (commFractionSeries w).mapMatrix.comp (splitCentralPolynomial φ)
  let g := (splitSeriesHom φ).comp (centralMonoidAlgebraSeries (gaussRefinement w))
  change f p = g p
  classical
  have hp : ∑ e ∈ p.coeff.support, AddMonoidAlgebra.single e (p.coeff e) = p :=
    AddMonoidAlgebra.sum_coeff_single p
  rw [← hp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => Matrix.ext fun i j => ?_
  change commFractionSeries w (algebraMap P RF
      (OrderPrice.splitTensorPolynomial
        (AddMonoidAlgebra.mapRingHom (ι →₀ ℕ) φ (AddMonoidAlgebra.single e (p.coeff e))) i j)) =
    splitSeriesHom φ (centralMonoidAlgebraSeries (gaussRefinement w)
      (AddMonoidAlgebra.single e (p.coeff e))) i j
  rw [AddMonoidAlgebra.mapRingHom_single, OrderPrice.splitTensorPolynomial_single,
    commFractionSeries_algebraMap]
  change centralMonoidAlgebraSeries (gaussRefinement w)
      (AddMonoidAlgebra.single e (φ (p.coeff e) i j)) = _
  rw [centralMonoidAlgebraSeries_single, centralMonoidAlgebraSeries_single]
  apply MNSeries.ext
  funext a
  simp only [coeff_splitSeriesHom, MNSeries.coeff_single]
  split_ifs <;> simp

/-- The split image of a nonzero central polynomial is an invertible matrix. -/
theorem splitCentralPolynomial_isUnit (φ : D →+* Matrix c c F)
    (p : Polys D ι) (hp : p ≠ 0) : IsUnit (splitCentralPolynomial φ p) := by
  let w : Cost := 0
  let y := fractionSeries w (ofPoly p)
  have hy : y ≠ 0 := map_ne_zero _ |>.mpr (map_ne_zero_iff ofPoly ofPoly_injective |>.mpr hp)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := MNSeries.mul_comm_of_comm }
  have hs : centralSeriesDet ((splitCentralPolynomial φ p).map (commFractionSeries w)) = 0 := by
    change ((commFractionSeries w).mapMatrix (splitCentralPolynomial φ p)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hval := leadingVal_splitSeries_det φ hy
  rw [← splitCentralPolynomial_series, hs, leadingVal.map_zero, leadingVal_apply_of_ne hy,
    ← WithTop.coe_nsmul] at hval
  exact WithTop.top_ne_coe hval

/-- The splitting representation extends to the division ring with central indeterminates. -/
def splitCentralFraction (φ : D →+* Matrix c c F) : Frac D ι →+* Matrix c c RF :=
  CentralMultivar.lift (splitCentralPolynomial φ) (splitCentralPolynomial_isUnit φ)

/-- The extended splitting representation agrees with the polynomial one on polynomials. -/
@[simp] theorem splitCentralFraction_ofPoly (φ : D →+* Matrix c c F) (p : Polys D ι) :
    splitCentralFraction φ (ofPoly p) = splitCentralPolynomial φ p :=
  CentralMultivar.lift_ofPoly _ _ _

/-- Splitting and extending the ordinary fractions to refined series commute. -/
theorem splitCentralFraction_series (φ : D →+* Matrix c c F) (w : Cost) (x : Frac D ι) :
    (splitCentralFraction φ x).map (commFractionSeries w) =
        splitSeriesHom φ (fractionSeries w x) := by
  obtain ⟨p, q, hq, hx⟩ := exists_clear_left x
  let f := (commFractionSeries w).mapMatrix.comp (splitCentralFraction φ)
  let g := (splitSeriesHom φ).comp (fractionSeries w)
  change f x = g x
  have he (r : Polys D ι) : f (ofPoly r) = g (ofPoly r) := by
    change (splitCentralFraction φ (ofPoly r)).map (commFractionSeries w) = _
    rw [splitCentralFraction_ofPoly, splitCentralPolynomial_series]
    rfl
  have hu : IsUnit (f (ofPoly q)) := by
    change IsUnit ((commFractionSeries w).mapMatrix (splitCentralFraction φ (ofPoly q)))
    rw [splitCentralFraction_ofPoly]
    exact (splitCentralPolynomial_isUnit φ q hq).map (commFractionSeries w).mapMatrix
  apply hu.mul_left_cancel
  rw [← map_mul, hx, he p, he q, ← map_mul, hx]

end

end Counting.GaussSeries
