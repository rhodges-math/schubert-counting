module

public import SchubertCounting.Paper.CountingCentralMultivarOre
public import SchubertCounting.Paper.CountingTensorGaussCost

/-! # Gauss valuations on central multivariable fractions

Evaluate the central variables at refined exponents, using the full exponent
vector to distinguish ties. The polynomial embedding extends to fractions.
Projecting the resulting series valuation gives the given central costs.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Multiplicative CentralMultivar

noncomputable section

variable {D Γ ι : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "G" => GaussRefinedGroup Γ ι
local notation "E" => (ι →₀ ℕ)
local notation "L" => MNSeries (Multiplicative G) D

/-- The series realization of the division ring with central variables. -/
def fractionSeries (w : E →+ Γ) : Frac D ι →+* L :=
  let f := centralMonoidAlgebraSeries (D := D) (gaussRefinement w)
  lift f fun _ hp => isUnit_iff_ne_zero.2
    (map_ne_zero_iff f (centralPolynomial_injective _ (gaussRefinement_injective w)) |>.2 hp)

/-- The series realization restricts on polynomials to the central monoid-algebra series. -/
@[simp] theorem fractionSeries_ofPoly (w : E →+ Γ) (p : Polys D ι) :
    fractionSeries w (ofPoly p) = centralMonoidAlgebraSeries (gaussRefinement w) p :=
  lift_ofPoly _ _ _

/-- The leading exponent including its exponent-vector refinement. -/
def fractionRefinedValue (w : E →+ Γ) : AddValuation (Frac D ι) (WithTop G) :=
  leadingVal.comap (fractionSeries w)

/-- The Gauss value of a fraction in the specified primary group. -/
def fractionGaussValue (w : E →+ Γ) : AddValuation (Frac D ι) (WithTop Γ) :=
  (fractionRefinedValue w).map projectGauss rfl

/-- The refined value of a polynomial is the refined weight of an exponent of least refined
weight in its support. -/
theorem fractionRefinedValue_ofPoly (w : E →+ Γ) (p : Polys D ι)
    {a : E} (ha : a ∈ p.coeff.support)
    (hmin : ∀ e ∈ p.coeff.support, gaussRefinement w a ≤ gaussRefinement w e) :
    fractionRefinedValue w (ofPoly p) = (gaussRefinement w a : G) := by
  change leadingVal (fractionSeries w (ofPoly p)) = _
  rw [fractionSeries_ofPoly]
  exact leadingVal_centralPolynomial _ (gaussRefinement_injective w) p ha hmin

/-- A nonzero polynomial has Gauss value equal to a minimum supported cost. -/
theorem fractionGaussValue_ofPoly (w : E →+ Γ) (p : Polys D ι)
    {a : E} (ha : a ∈ p.coeff.support)
    (hmin : ∀ e ∈ p.coeff.support, gaussRefinement w a ≤ gaussRefinement w e) :
    fractionGaussValue w (ofPoly p) = (w a : Γ) := by
  change projectGauss (fractionRefinedValue w (ofPoly p)) = _
  rw [fractionRefinedValue_ofPoly w p ha hmin]
  rfl

/-- A cleared fraction has the difference of the first numerator and denominator exponents. -/
theorem fractionRefinedValue_clear (w : E →+ Γ) {x : Frac D ι} (p q : Polys D ι)
    (h : ofPoly q * x = ofPoly p) {a b : E}
    (ha : a ∈ p.coeff.support) (hb : b ∈ q.coeff.support)
    (haMin : ∀ e ∈ p.coeff.support, gaussRefinement w a ≤ gaussRefinement w e)
    (hbMin : ∀ e ∈ q.coeff.support, gaussRefinement w b ≤ gaussRefinement w e) :
    fractionRefinedValue w x = (gaussRefinement w a - gaussRefinement w b : G) := by
  have hq : ofPoly q ≠ 0 := by
    apply (map_ne_zero_iff ofPoly ofPoly_injective).2
    intro hq
    simp [hq] at hb
  have hx : x = (ofPoly q)⁻¹ * ofPoly p := by
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  conv_lhs => rw [hx]
  rw [AddValuation.map_mul, AddValuation.map_inv, fractionRefinedValue_ofPoly w p ha haMin,
    fractionRefinedValue_ofPoly w q hb hbMin]
  change (↑(-gaussRefinement w b) : WithTop G) + ↑(gaussRefinement w a) = _
  rw [← WithTop.coe_add, sub_eq_add_neg, add_comm]

/-- Gauss values of cleared fractions subtract the least supported costs. -/
theorem fractionGaussValue_clear (w : E →+ Γ) {x : Frac D ι} (p q : Polys D ι)
    (h : ofPoly q * x = ofPoly p) {a b : E}
    (ha : a ∈ p.coeff.support) (hb : b ∈ q.coeff.support)
    (haMin : ∀ e ∈ p.coeff.support, gaussRefinement w a ≤ gaussRefinement w e)
    (hbMin : ∀ e ∈ q.coeff.support, gaussRefinement w b ≤ gaussRefinement w e) :
    fractionGaussValue w x = (w a - w b : Γ) := by
  change projectGauss (fractionRefinedValue w x) = _
  rw [fractionRefinedValue_clear w p q h ha hb haMin hbMin]
  change ((gaussPrimary (gaussRefinement w a - gaussRefinement w b) : Γ) : WithTop Γ) = _
  rw [map_sub, gaussPrimary_refine, gaussPrimary_refine]

end

end Counting.GaussSeries
