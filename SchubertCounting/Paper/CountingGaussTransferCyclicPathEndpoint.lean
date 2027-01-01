module

public import SchubertCounting.Paper.CountingGaussTransferCyclicPathPolynomials
public import SchubertCounting.Paper.CountingGaussTransferBlockLimit

/-!
# The cyclic graph at zero increments

Deleting the increment coordinates specializes the interpolated incidence
to its constant term. The cyclic span theorem controls the values along
the path, and the fixed-endpoint inverse argument transports the graph test.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial Incidence BruhatIntervals.TypeA Filter Set

variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}
variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀
local notation "Idx" => ChartAnchorVar u v w₀
local notation "BIdx" => (c × c)
local notation "Vars" => CyclicPathVar u v w₀ c
local notation "Fix" => CyclicFixedVar u v w₀ c
local notation "P" => MvPolynomial Vars F
local notation "P₀" => MvPolynomial Fix F
local notation "RF" => FractionRing (MvPolynomial Vars F)
local notation "RF₀" => FractionRing (MvPolynomial Fix F)
local notation "Rows" => (LowerPos n × BIdx)
local notation "Cols" => (AllowedPos z × BIdx)
local notation "e" => (cyclicFixedInclusion : Fix → Vars)
local notation "he" => (cyclicFixedInclusion_injective : Function.Injective e)
local notation "fixedMap" => (renameFraction (F := F) e he)

local notation "wβ" β => gaussCosts (cyclicCoordinateCost (c := c) β)
local notation "sβ" => gaussCosts (cyclicCoordinateSlope : Vars → ℚ)

/-- The split incidence with all increments set to zero. -/
noncomputable def cyclicFixedIncidence (φ : D →+* Matrix c c F) (b : BIdx → D) :
    Matrix Rows Cols RF₀ :=
  (cyclicPathIncidencePoly φ b).map ((algebraMap P₀ RF₀).comp (killCompl (R := F) he).toRingHom)

/-- The independent anchor blocks in the retained field. -/
noncomputable def cyclicFixedAnchors (φ : D →+* Matrix c c F) (b : BIdx → D) : Cols → RF₀ :=
  (algebraMap P₀ RF₀).comp (killCompl (R := F) he).toRingHom ∘ cyclicPathAnchorsPoly φ b

/-- The Gauss valuation on the retained rational field. -/
noncomputable def cyclicFixedVal (β : Idx → ℝ) : AddValuation RF₀ (WithTop ℝ) :=
  weightedGaussFrac zeroConstantValuation ((wβ β).comp (Finsupp.mapDomain.addMonoidHom e))

/-- The Gauss valuation at common increment cost h. -/
noncomputable def cyclicPathVal (β : Idx → ℝ) (h : ℝ) : AddValuation RF (WithTop ℝ) :=
  weightedGaussFrac zeroConstantValuation (cyclicPathWeight β h)

omit [DecidableEq c] in
/-- The fixed-coordinate Gauss values agree along the entire path. -/
theorem cyclicPathVal_fixed (β : Idx → ℝ) (h : ℝ) (x : RF₀) :
    cyclicPathVal β h (fixedMap x) = cyclicFixedVal β x := by
  apply weightedGaussFrac_rename_of_costs
  intro m
  change (sβ (m.mapDomain e)) • h + (wβ β) (m.mapDomain e) = (wβ β) (m.mapDomain e)
  rw [cyclicCoordinateSlope_eq_deletedDegree, deletedDegree_mapDomain, zero_smul, zero_add]

/-- In each entry the error of setting the increments to zero tends
to infinite Gauss value. -/
theorem eventually_cyclicFixedIncidence_error (φ : D →+* Matrix c c F) (b : BIdx → D)
    (β : Idx → ℝ) (B : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∀ (i : Rows) (j : Cols), (B : WithTop ℝ) ≤ cyclicPathVal β h
      (((cyclicPathIncidence φ b : Matrix Rows Cols RF) -
          (cyclicFixedIncidence φ b).map fixedMap) i j) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ht := eventually_weightedGaussFrac_killCompl e he (zeroConstantValuation (K := F))
    (wβ β) sβ (by rw [cyclicCoordinateSlope_eq_deletedDegree]; exact fun _ => deletedDegree_pos e)
    (cyclicPathIncidencePoly φ b i j) B
  filter_upwards [ht] with h hh
  rw [← cyclicPathIncidencePoly_algebraMap]
  exact hh

variable [cycOrder : LinearOrder (CyclicPathVar u v w₀ c)]
variable [cycWF : @WellFoundedLT (CyclicPathVar u v w₀ c) cycOrder.toLT]

end Counting.GaussSeries
