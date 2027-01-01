module

public import SchubertCounting.Paper.CountingCentralGaussValued
public import SchubertCounting.Paper.CountingCentralMultivarOps
public import SchubertCounting.Paper.CountingCentralMultivarRight

/-! # The Gauss valuation on the division ring of central fractions -/

@[expose] public section

namespace Counting.CentralMultivar

open scoped nonZeroDivisors

noncomputable section

variable {D Γ σ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Fintype σ]
variable (v : AddValuation D (WithTop Γ)) (w : (σ →₀ ℕ) →+ Γ)

local notation "P" => Polys D σ
local notation "F" => Frac D σ
local notation "G" => Multiplicative ((WithTop Γ)ᵒᵈ)

/-- The weighted Gauss valuation on polynomials, as a multiplicative valuation. -/
abbrev polynomialVal : Valuation P G := (weightedGaussVal v w).toValuation

/-- A nonzero polynomial has nonzero weighted Gauss value. -/
theorem polynomialVal_ne_zero {p : P} (hp : p ≠ 0) : polynomialVal v w p ≠ 0 := by
  obtain ⟨d, hd, hval⟩ := exists_weightedGauss_eq v w hp
  change weightedGauss v w p ≠ ⊤
  rw [hval]
  exact fun h => Finsupp.mem_support_iff.mp hd ((weightedTerm_eq_top v w).mp h)

/-- The weighted Gauss values of nonzero polynomials, as units of the value group. -/
def denominatorValue : P⁰ →* Gˣ where
  toFun s :=
    Units.mk0 (polynomialVal v w s) (polynomialVal_ne_zero v w (nonZeroDivisors.coe_ne_zero s))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp)

/-- The weighted Gauss valuation extended multiplicatively to the central fractions. -/
def fractionMulValue : F →* G :=
  OreLocalization.universalMulHom (polynomialVal v w).toMonoidHom (denominatorValue v w)
    fun _ => rfl

@[simp] private theorem fractionMulValue_ofPoly (p : P) :
    fractionMulValue v w (ofPoly p) = polynomialVal v w p :=
  OreLocalization.universalMulHom_commutes _ _ _

/-- The extended weighted Gauss value of a sum is at most the larger of the two values. -/
theorem fractionMulValue_add (x y : F) :
    fractionMulValue v w (x + y) ≤ max (fractionMulValue v w x) (fractionMulValue v w y) := by
  obtain ⟨p, q, hq, hx⟩ := exists_clear_left x
  obtain ⟨r, s, hs, hy⟩ := exists_clear_left y
  obtain ⟨a, b, ha, _, hab, hxy⟩ := clear_left_add hq hs hx hy
  let f := fractionMulValue v w
  let denom := ofPoly (a * q)
  have ha' : ofPoly (a * q) * x = ofPoly (a * p) := by rw [map_mul, mul_assoc, hx, map_mul]
  have hb' : ofPoly (a * q) * y = ofPoly (b * r) := by rw [hab, map_mul, mul_assoc, hy, map_mul]
  have hdenom : f denom ≠ 0 := by
    change fractionMulValue v w (ofPoly (a * q)) ≠ 0
    rw [fractionMulValue_ofPoly]
    exact polynomialVal_ne_zero v w (mul_ne_zero ha hq)
  apply (mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr hdenom)).mp
  change f denom * f (x + y) ≤ f denom * max (f x) (f y)
  rw [← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul]
  change f (ofPoly (a * q) * (x + y)) ≤ max (f (ofPoly (a * q) * x)) (f (ofPoly (a * q) * y))
  rw [hxy, ha', hb', fractionMulValue_ofPoly, fractionMulValue_ofPoly, fractionMulValue_ofPoly]
  exact (polynomialVal v w).map_add _ _

/-- The valuation extends through the Ore presentation by taking numerator value
minus denominator value. -/
def weightedGaussFrac : AddValuation F (WithTop Γ) :=
  AddValuation.ofValuation
    { toFun := fractionMulValue v w
      map_one' := map_one _
      map_zero' := by simpa only [map_zero] using fractionMulValue_ofPoly v w (0 : P)
      map_mul' := map_mul _
      map_add_le_max' := fractionMulValue_add v w }

/-- On polynomials the extended valuation is the weighted Gauss valuation. -/
@[simp] theorem weightedGaussFrac_ofPoly (p : P) :
    weightedGaussFrac v w (ofPoly p) = weightedGauss v w p :=
  fractionMulValue_ofPoly v w p

/-- A right numerator and denominator have the stated Gauss value difference. -/
theorem weightedGaussFrac_right_div (p q : P) :
    weightedGaussFrac v w (ofPoly p * (ofPoly q)⁻¹) =
      weightedGauss v w p - weightedGauss v w q := by
  rw [AddValuation.map_mul, AddValuation.map_inv, weightedGaussFrac_ofPoly,
    weightedGaussFrac_ofPoly, sub_eq_add_neg]

/-- Lemma 5.4 (ii). Every element has a right-denominator representation with the claimed value.
-/
theorem weightedGauss_rightFractions (x : F) :
    ∃ p q : P, q ≠ 0 ∧ x = ofPoly p * (ofPoly q)⁻¹ ∧
      weightedGaussFrac v w x = weightedGauss v w p - weightedGauss v w q := by
  obtain ⟨p, q, hq, h⟩ := exists_clear_right x
  have hq' : ofPoly q ≠ 0 := (map_ne_zero_iff ofPoly ofPoly_injective).mpr hq
  have he : x = ofPoly p * (ofPoly q)⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ hq', mul_one]
  exact ⟨p, q, hq, he, he.symm ▸ weightedGaussFrac_right_div v w p q⟩

/-- The Gauss value of a product of central polynomials is the sum of the two values. -/
theorem weightedGauss_multiplicative (p q : P) :
    weightedGauss v w (p * q) = weightedGauss v w p + weightedGauss v w q :=
  (weightedGaussVal v w).map_mul p q

end
end Counting.CentralMultivar
