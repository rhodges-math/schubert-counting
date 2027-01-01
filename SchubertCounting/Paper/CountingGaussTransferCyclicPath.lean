module

public import SchubertCounting.Paper.CountingGaussTransferCyclicCoordinateSplit
public import SchubertCounting.Paper.CountingGaussTransferCyclicGeometry

/-!
# The cyclic interpolation variables

Each parameter has a fixed central monomial and an independent generic
increment of common cost. Each fixed anchor monomial is multiplied by an
independent generic cyclic matrix with all coordinate costs zero.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix MvPolynomial Incidence
open scoped Counting.GaussSeries

variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]
variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}

local notation "Idx" => ChartAnchorVar u v w₀
local notation "CIdx" => c × c

/-- Central variables for fixed monomials and for each independent cyclic
matrix coordinate. -/
abbrev CyclicPathVar (u v w₀ : Equiv.Perm (Fin n)) (c : Type*) :=
  ChartAnchorVar u v w₀ ⊕ (ChartAnchorVar u v w₀ × (c × c))

local notation "Vars" => CyclicPathVar u v w₀ c
local notation "RF" => FractionRing (MvPolynomial Vars F)

/-- Only the two lists of increments have varying coordinate costs. -/
def cyclicCoordinateSlope : Vars → ℚ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _, _) => 1
  | Sum.inr (Sum.inr (Sum.inl _), _) => 1
  | Sum.inr (Sum.inr (Sum.inr _), _) => 0

/-- The fixed parameter and anchor costs. All matrix coordinates have fixed part zero. -/
def cyclicCoordinateCost (β : Idx → ℝ) : Vars → ℝ :=
  Sum.elim β (fun _ => 0)

/-- The full monomial weight at the common increment cost. -/
noncomputable def cyclicPathWeight (β : Idx → ℝ) (h : ℝ) : (Vars →₀ ℕ) →+ ℝ :=
  affineMonomialWeight (gaussCosts (cyclicCoordinateCost (c := c) β))
    (gaussCosts (cyclicCoordinateSlope (u := u) (v := v) (w₀ := w₀) (c := c))) h

omit [Fintype c] [DecidableEq c] in
/-- The weight of a fixed variable is its value `β i`. -/
@[simp] theorem cyclicPathWeight_fixed (β : Idx → ℝ) (h : ℝ) (i : Idx) :
    cyclicPathWeight (c := c) β h (Finsupp.single (Sum.inl i) 1) = β i := by
  change (gaussCosts (cyclicCoordinateSlope (u := u) (v := v) (w₀ := w₀) (c := c))
      (Finsupp.single (Sum.inl i) 1)) • h +
    gaussCosts (cyclicCoordinateCost (c := c) β) (Finsupp.single (Sum.inl i) 1) = β i
  simp [cyclicCoordinateSlope, cyclicCoordinateCost]

omit [Fintype c] [DecidableEq c] in
/-- The weight of a coordinate variable is its slope times `h`. -/
@[simp] theorem cyclicPathWeight_coord (β : Idx → ℝ) (h : ℝ) (i : Idx) (k : CIdx) :
    cyclicPathWeight β h (Finsupp.single (Sum.inr (i, k)) 1) =
      cyclicCoordinateSlope (Sum.inr (i, k) : Vars) • h := by
  change (gaussCosts (cyclicCoordinateSlope (u := u) (v := v) (w₀ := w₀) (c := c))
      (Finsupp.single (Sum.inr (i, k)) 1)) • h +
    gaussCosts (cyclicCoordinateCost (c := c) β) (Finsupp.single (Sum.inr (i, k)) 1) = _
  simp [cyclicCoordinateCost]

variable [cycOrder : LinearOrder (CyclicPathVar u v w₀ c)]
variable [cycWF : @WellFoundedLT (CyclicPathVar u v w₀ c) cycOrder.toLT]

/-- The cyclic parameter or anchor after adjoining the central series variables. -/
noncomputable def cyclicPathValue (b : CIdx → D) (β : Idx → ℝ) (h : ℝ) (a₀ : D) (i : Idx) :
    MNSeries (Multiplicative (GaussRefinedGroup ℝ (CyclicPathVar u v w₀ c))) D :=
  coordinateSeries (D := D) (cyclicPathWeight (c := c) β h) (Sum.inl i) *
    centralMonoidAlgebraSeries (gaussRefinement (cyclicPathWeight (c := c) β h))
      (AddMonoidAlgebra.single 0 a₀ + linearCoordinates (fun k : CIdx => (Sum.inr (i, k) : Vars)) b)

/-- The symbolic split block for the same parameter or anchor. -/
noncomputable def cyclicPathBlock (φ : D →+* Matrix c c F) (b : CIdx → D) (a₀ : D) (i : Idx) :
    Matrix c c RF :=
  Matrix.scalar c (algebraMap (MvPolynomial Vars F) RF (X (Sum.inl i))) *
    coordinateBlockFraction φ (fun k => Sum.inr (i, k)) b a₀

omit [DecidableEq c] in
/-- Parameters retain their assigned weights for all nonnegative common costs. -/
theorem cyclicPathValue_parameter (b : CIdx → D) (β : Idx → ℝ) (h : ℝ) (hh : 0 ≤ h) (i : Idx) :
    (leadingVal.map projectGauss rfl :
      AddValuation (MNSeries (Multiplicative (GaussRefinedGroup ℝ (CyclicPathVar u v w₀ c))) D)
        (WithTop ℝ))
      (cyclicPathValue b β h 1 i) = ↑(β i) := by
  rw [cyclicPathValue, AddValuation.map_mul, primaryValue_coordinateSeries, cyclicPathWeight_fixed,
    primaryValue_add_linearCoordinates _ _ _ one_ne_zero, add_zero]
  intro k
  rw [cyclicPathWeight_coord]
  rcases i with i | (i | i) <;> simp [cyclicCoordinateSlope, hh]

omit [DecidableEq c] in
/-- Independent anchor coordinates, all of cost zero, preserve the assigned
anchor value. -/
theorem cyclicPathValue_anchor (b : CIdx → D) (hb : ∃ k, b k ≠ 0) (β : Idx → ℝ) (h : ℝ)
    (i : AllowedPos (Fin.revPerm * w₀)) :
    (leadingVal.map projectGauss rfl :
      AddValuation (MNSeries (Multiplicative (GaussRefinedGroup ℝ (CyclicPathVar u v w₀ c))) D)
        (WithTop ℝ))
      (cyclicPathValue b β h 0 (Sum.inr (Sum.inr i))) = ↑(β (Sum.inr (Sum.inr i))) := by
  rw [cyclicPathValue, AddValuation.map_mul, primaryValue_coordinateSeries, cyclicPathWeight_fixed,
    AddMonoidAlgebra.single_zero, zero_add,
    primaryValue_linearCoordinates _ _ (fun i j hij => (Prod.mk.inj (Sum.inr.inj hij)).2)
      _ hb 0, WithTop.coe_zero, add_zero]
  intro k
  rw [cyclicPathWeight_coord]
  simp [cyclicCoordinateSlope]

private theorem splitSeriesHom_coordinateSeries (φ : D →+* Matrix c c F)
    (w : (Vars →₀ ℕ) →+ ℝ) (i : Vars) :
    splitSeriesHom φ (coordinateSeries (D := D) w i) =
        Matrix.scalar c (coordinateSeries (D := F) w i) := by
  rw [coordinateSeries, MNSeries.of_apply, splitSeriesHom_single, map_one, Matrix.scalar_apply]
  rw [coordinateSeries, MNSeries.of_apply]
  ext p q
  simp only [Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs
  · rfl
  · rw [MNSeries.single_zero]

/-- Splitting a cyclic parameter or anchor is entrywise evaluation of the
corresponding symbolic rational block. -/
theorem split_cyclicPathValue (φ : D →+* Matrix c c F)
    (b : CIdx → D) (β : Idx → ℝ) (h : ℝ) (a₀ : D) (i : Idx) :
    splitSeriesHom φ (cyclicPathValue b β h a₀ i) =
      (cyclicPathBlock φ b a₀ i).map (commFractionSeries (cyclicPathWeight β h)) := by
  rw [cyclicPathValue, map_mul, split_coordinates_evaluated, splitSeriesHom_coordinateSeries,
    cyclicPathBlock, Matrix.map_mul]
  congr 1
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_map (map_zero _),
    commFractionSeries_coordinate]

end Counting.GaussSeries
