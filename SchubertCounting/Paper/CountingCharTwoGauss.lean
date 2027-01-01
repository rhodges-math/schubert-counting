module

public import SchubertCounting.Paper.CountingCharTwoPadic
public import SchubertCounting.Paper.CountingGaussTransferFraction
public import SchubertCounting.Paper.CountingSpanValue

/-!
# Integral p-adic minima as rational function values

For integral coefficients, the varying p-adic order is the affine slope of a
term and the monomial weight is its intercept. The values of quotients
therefore agree with the real piecewise-affine cost differences.
-/

@[expose] public section

namespace Counting

open MvPolynomial GaussCostTerm

variable {σ : Type*} (p : ℕ) [Fact p.Prime]
variable (ω : (σ →₀ ℕ) →+ ℝ)

private theorem padic_term_eq {f : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : m ∈ f.support) {h : ℝ} (hh : 0 ≤ h) :
    weightedTerm (scaledPadicVal p h hh) ω (f.map (Int.castRingHom ℚ)) m =
      (↑((padicCostTerm p ω f m).eval h) : WithTop ℝ) := by
  have hn : (↑(f.coeff m) : ℚ) ≠ 0 := by exact_mod_cast mem_support_iff.mp hm
  rw [weightedTerm, coeff_map]
  change scaledPadicVal p h hh (↑(f.coeff m) : ℚ) + (ω m : WithTop ℝ) = _
  rw [scaledPadicVal_apply p hn, padicValRat.of_int, ← WithTop.coe_add]
  apply WithTop.coe_inj.mpr
  simp only [padicCostTerm, GaussCostTerm.eval, Rat.smul_def, Rat.cast_natCast, Int.cast_natCast]
  rw [mul_comm h]

/-- The p-adic valuation of an integral polynomial is its finite minimum over all terms. -/
theorem weightedGauss_integralPadicMin {f : MvPolynomial σ ℤ} (hf : f ≠ 0) {h : ℝ}
    (hh : 0 ≤ h) :
    weightedGauss (scaledPadicVal p h hh) ω (f.map (Int.castRingHom ℚ)) =
      (↑(integralPadicMin p ω hf h) : WithTop ℝ) := by
  let _ : Nonempty (f.support : Type _) := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hf)
  let t := fun m : f.support => padicCostTerm p ω f m.1
  change _ = (↑(minValue t h) : WithTop ℝ)
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_minValue_eq t h
    rw [hm, ← padic_term_eq p ω m.2 hh]
    exact weightedGauss_le_term _ _ _ _
  · refine (le_weightedGauss_iff _ _).mpr fun m => ?_
    by_cases hm : m ∈ f.support
    · rw [padic_term_eq p ω hm hh]
      exact WithTop.coe_le_coe.mpr (minValue_le t h ⟨m, hm⟩)
    · simp [weightedTerm, coeff_map, notMem_support_iff.mp hm]

/-- The image of an integral polynomial in the rational function field. -/
noncomputable def integralGaussFrac (f : MvPolynomial σ ℤ) :
    FractionRing (MvPolynomial σ ℚ) :=
  algebraMap _ _ (map (Int.castRingHom ℚ) f)

private theorem integralGaussFrac_ne_zero {f : MvPolynomial σ ℤ} (hf : f ≠ 0) :
    integralGaussFrac f ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (Int.cast_injective))).mpr hf)

variable [Fintype σ]

/-- The value of an integral polynomial in the rational function field. -/
theorem val0_integralGaussFrac {f : MvPolynomial σ ℤ} (hf : f ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    val0 (weightedGaussFrac (scaledPadicVal p h hh) ω) (integralGaussFrac f) =
      integralPadicMin p ω hf h := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 _ (integralGaussFrac_ne_zero hf), integralGaussFrac,
    weightedGaussFrac_algebraMap, weightedGauss_integralPadicMin _ _ hf hh]

/-- The value of a quotient of two integral polynomials is the difference of their minima. -/
theorem val0_integralGaussFrac_div {f g : MvPolynomial σ ℤ} (hf : f ≠ 0) (hg : g ≠ 0)
    {h : ℝ} (hh : 0 ≤ h) :
    val0 (weightedGaussFrac (scaledPadicVal p h hh) ω) (integralGaussFrac f / integralGaussFrac g) =
      integralPadicMin p ω hf h - integralPadicMin p ω hg h := by
  have hfn := integralGaussFrac_ne_zero hf
  have hgn := integralGaussFrac_ne_zero hg
  rw [div_eq_mul_inv, val0_mul _ hfn (inv_ne_zero hgn), val0_inv _ hgn,
    val0_integralGaussFrac p ω hf hh, val0_integralGaussFrac p ω hg hh, sub_eq_add_neg]

end Counting
