module

public import SchubertCounting.Paper.CountingCentralMultivarGauss
public import SchubertCounting.Paper.CountingGaussTransferCommFraction

/-!
# Generic increments and anchors in the refined series model

A constant plus increments of nonnegative common cost has constant value.
A nonzero linear combination of independent anchor coordinates of cost
zero also has value zero. The same expressions split as the ordinary
generic coordinate matrices.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix CentralMultivar Multiplicative

variable {D F ι j c : Type*} [DivisionRing D] [Field F] [Fintype ι] [LinearOrder ι]
variable [WellFoundedLT ι] [Fintype j] [Fintype c] [DecidableEq c]

local notation "𝒢" => Multiplicative (GaussRefinedGroup ℝ ι)
local notation "Cost" => ((ι →₀ ℕ) →+ ℝ)

/-- A central variable as a refined series monomial. -/
noncomputable def coordinateSeries (w : Cost) (i : ι) : MNSeries 𝒢 D :=
  MNSeries.of (ofAdd (gaussRefinement w (Finsupp.single i 1)))

/-- A linear polynomial in a family of independent central coordinates. -/
noncomputable def linearCoordinates (idx : j → ι) (b : j → D) : Polys D ι :=
  ∑ k, AddMonoidAlgebra.single (Finsupp.single (idx k) 1) (b k)

omit [Fintype ι] [WellFoundedLT ι] in
private theorem linearCoordinates_coeff (idx : j → ι) (b : j → D) (m : ι →₀ ℕ) :
    (linearCoordinates idx b).coeff m =
      ∑ k, if Finsupp.single (idx k) 1 = m then b k else 0 := by
  simp only [linearCoordinates, AddMonoidAlgebra.coeff_sum, sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl

omit [Fintype ι] [WellFoundedLT ι] in
private theorem linearCoordinates_coeff_zero (idx : j → ι) (b : j → D) :
    (linearCoordinates idx b).coeff 0 = 0 := by
  rw [linearCoordinates_coeff]
  apply Finset.sum_eq_zero
  intro k _
  exact ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)

omit [Fintype ι] [WellFoundedLT ι] in
private theorem linearCoordinates_coeff_coord (idx : j → ι) (hi : Function.Injective idx)
    (b : j → D) (k : j) :
    (linearCoordinates idx b).coeff (Finsupp.single (idx k) 1) = b k := by
  classical
  rw [linearCoordinates_coeff, Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
  · intro l _ hl
    exact ite_eq_right (fun h => hl (hi (Finsupp.single_left_injective one_ne_zero h)))
  · simp

omit [Fintype ι] [WellFoundedLT ι] in
private theorem linearCoordinates_support (idx : j → ι) (b : j → D)
    {m : ι →₀ ℕ} (hm : m ∈ (linearCoordinates idx b).coeff.support) :
    ∃ l, m = Finsupp.single (idx l) 1 := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hm
  rw [linearCoordinates_coeff]
  apply Finset.sum_eq_zero
  intro k _
  exact ite_eq_right (Ne.symm (h k))

omit [Fintype ι] in
/-- The projected value of a polynomial evaluated as a refined series is
the minimum over its supported primary costs. -/
theorem primaryValue_polynomial_of_min (w : Cost) (p : Polys D ι)
    {m : ι →₀ ℕ} (hm : m ∈ p.coeff.support) (hmin : ∀ k ∈ p.coeff.support, w m ≤ w k) :
    (leadingVal.map projectGauss rfl : AddValuation (MNSeries 𝒢 D) (WithTop ℝ))
      (centralMonoidAlgebraSeries (gaussRefinement w) p) = ↑(w m) := by
  obtain ⟨k, hk, hRef, hPrimary⟩ := exists_gauss_minimum p.coeff.support ⟨m, hm⟩ w
  have he : w k = w m := le_antisymm (hPrimary m hm) (hmin k hk)
  change projectGauss (leadingVal (centralMonoidAlgebraSeries (gaussRefinement w) p)) = _
  rw [leadingVal_centralPolynomial _ (gaussRefinement_injective w) p hk hRef]
  exact congrArg ((↑) : ℝ → WithTop ℝ) he

omit [Fintype ι] in
/-- A single central variable has its assigned cost. -/
theorem primaryValue_coordinateSeries (w : Cost) (i : ι) :
    (leadingVal.map projectGauss rfl : AddValuation (MNSeries 𝒢 D) (WithTop ℝ))
      (coordinateSeries w i) = ↑(w (Finsupp.single i 1)) := by
  classical
  let m := Finsupp.single i 1
  let p := AddMonoidAlgebra.single m (1 : D)
  have hp : p.coeff.support = {m} := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single]
    exact one_ne_zero
  rw [coordinateSeries, MNSeries.of_apply]
  rw [← centralMonoidAlgebraSeries_single (gaussRefinement w) m (1 : D)]
  exact primaryValue_polynomial_of_min w p
      (by rw [hp]; exact Finset.mem_singleton.mpr rfl) fun k hk => by
    rw [hp, Finset.mem_singleton] at hk
    rw [hk]

omit [Fintype ι] in
/-- A nonzero linear combination of independent coordinates with a common
cost has exactly that cost. -/
theorem primaryValue_linearCoordinates (w : Cost) (idx : j → ι) (hi : Function.Injective idx)
    (b : j → D) (hb : ∃ j, b j ≠ 0) (cost₀ : ℝ)
    (hcost : ∀ j, w (Finsupp.single (idx j) 1) = cost₀) :
    (leadingVal.map projectGauss rfl : AddValuation (MNSeries 𝒢 D) (WithTop ℝ))
      (centralMonoidAlgebraSeries (gaussRefinement w) (linearCoordinates idx b)) = ↑cost₀ := by
  obtain ⟨l, hl⟩ := hb
  have hs : Finsupp.single (idx l) 1 ∈ (linearCoordinates idx b).coeff.support :=
    Finsupp.mem_support_iff.mpr ((linearCoordinates_coeff_coord idx hi b l).symm ▸ hl)
  rw [← hcost l]
  apply primaryValue_polynomial_of_min w _ hs
  intro m hm
  obtain ⟨k, rfl⟩ := linearCoordinates_support idx b hm
  rw [hcost l, hcost k]

omit [Fintype ι] in
/-- A nonzero constant plus the independent coordinates of nonnegative cost
has value zero. -/
theorem primaryValue_add_linearCoordinates (w : Cost) (idx : j → ι)
    (b : j → D) {a : D} (ha : a ≠ 0)
    (hcost : ∀ j, 0 ≤ w (Finsupp.single (idx j) 1)) :
    (leadingVal.map projectGauss rfl : AddValuation (MNSeries 𝒢 D) (WithTop ℝ))
      (centralMonoidAlgebraSeries (gaussRefinement w)
        (AddMonoidAlgebra.single 0 a + linearCoordinates idx b)) = 0 := by
  let p := AddMonoidAlgebra.single 0 a + linearCoordinates idx b
  have h0 : (0 : ι →₀ ℕ) ∈ p.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [show p.coeff 0 = a by
      simp [p, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
          linearCoordinates_coeff_zero]]
    exact ha
  rw [← WithTop.coe_zero, ← w.map_zero, primaryValue_polynomial_of_min w p h0]
  intro m hm
  by_cases hz : m = 0
  · simp [hz]
  have hm' : m ∈ (linearCoordinates idx b).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    have hm := Finsupp.mem_support_iff.mp hm
    simpa [p, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Ne.symm hz] using hm
  obtain ⟨k, rfl⟩ := linearCoordinates_support idx b hm'
  rw [w.map_zero]
  exact hcost k

/-- Coefficientwise splitting of a single series monomial. -/
theorem splitSeriesHom_single (φ : D →+* Matrix c c F) (g : 𝒢) (b : D) :
    splitSeriesHom φ (MNSeries.single g b) = (φ b).map (MNSeries.single g) := by
  classical
  apply Matrix.ext
  intro i j
  apply MNSeries.ext
  funext a
  by_cases h : a = g <;>
    simp [coeff_splitSeriesHom, Matrix.map_apply, MNSeries.coeff_single, h]

omit [Fintype ι] in
/-- In the ordinary split rational field each coordinate is sent to the
same refined monomial as in the cyclic series model. -/
theorem commFractionSeries_coordinate (w : Cost) (i : ι) :
    commFractionSeries w (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
      (MvPolynomial.X i)) = coordinateSeries (D := F) w i := by
  rw [commFractionSeries_algebraMap]
  change centralMonoidAlgebraSeries (gaussRefinement w)
    (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = _
  rw [centralMonoidAlgebraSeries_single, coordinateSeries, MNSeries.of_apply]

end Counting.GaussSeries
