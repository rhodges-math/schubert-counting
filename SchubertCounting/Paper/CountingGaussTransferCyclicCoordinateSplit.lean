module

public import SchubertCounting.Paper.CountingGaussTransferCyclicParameters

/-!
# Evaluating the split cyclic coordinates

The symbolic split matrix obtained from cyclic coordinates has rational
entries. Evaluating those entries in the refined series model gives
exactly the coefficientwise split image of the corresponding cyclic
element, including its optional constant term.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix MvPolynomial Multiplicative

variable {D F ι j c : Type*} [DivisionRing D] [Field F] [Fintype ι] [LinearOrder ι]
variable [WellFoundedLT ι] [Fintype j] [Fintype c] [DecidableEq c]

local notation "𝒢" => Multiplicative (GaussRefinedGroup ℝ ι)
local notation "RF" => FractionRing (MvPolynomial ι F)

/-- The ordinary polynomial block in a family of split coordinates. -/
noncomputable def coordinateBlockPolynomial (φ : D →+* Matrix c c F) (idx : j → ι)
    (b : j → D) (a : D) : Matrix c c (MvPolynomial ι F) :=
  fun p q => C (φ a p q) + ∑ k, C (φ (b k) p q) * X (idx k)

/-- The ordinary rational block represented by the split cyclic coordinates. -/
noncomputable def coordinateBlockFraction (φ : D →+* Matrix c c F) (idx : j → ι)
    (b : j → D) (a : D) : Matrix c c RF :=
  (coordinateBlockPolynomial φ idx b a).map (algebraMap _ RF)

omit [Fintype ι] in
/-- Constant rational functions become constant series. -/
theorem commFractionSeries_constant (w : (ι →₀ ℕ) →+ ℝ) (x : F) :
    commFractionSeries w (algebraMap (MvPolynomial ι F) RF (MvPolynomial.C x)) =
      MNSeries.C x := by
  rw [commFractionSeries_algebraMap]
  change centralMonoidAlgebraSeries (gaussRefinement w) (AddMonoidAlgebra.single 0 x) = _
  rw [centralMonoidAlgebraSeries_single, map_zero, ofAdd_zero, MNSeries.C_apply]

/-- Evaluating the symbolic coordinate block agrees with splitting the
cyclic linear combination coefficientwise. -/
theorem split_coordinates_evaluated (φ : D →+* Matrix c c F) (w : (ι →₀ ℕ) →+ ℝ)
    (idx : j → ι) (b : j → D) (a : D) :
    splitSeriesHom φ (centralMonoidAlgebraSeries (gaussRefinement w)
      (AddMonoidAlgebra.single 0 a + linearCoordinates idx b)) =
      (coordinateBlockFraction φ idx b a).map (commFractionSeries w) := by
  simp only [linearCoordinates, map_add, map_sum, centralMonoidAlgebraSeries_single,
    map_zero, ofAdd_zero, splitSeriesHom_single]
  apply Matrix.ext
  intro p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply, coordinateBlockFraction,
    coordinateBlockPolynomial, map_add, map_mul, map_sum, commFractionSeries_constant,
    commFractionSeries_coordinate]
  rw [MNSeries.C_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [coordinateSeries, MNSeries.of_apply, MNSeries.C_apply, MNSeries.single_mul_single,
    one_mul, mul_one]

end Counting.GaussSeries
