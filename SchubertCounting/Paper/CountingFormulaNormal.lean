module

public import SchubertCounting.Paper.CountingFormulaResidue
public import SchubertCounting.Paper.CountingLabelValue

/-!
# Normalized polynomials at scaled parameters (proof of Theorem 1.5)

"Substitute `q_i = s^{W_i} r_i`, with `r_i` units. Each nonzero numerator and denominator in `q`
becomes, after removing the monomial in `s` of its value, an integral polynomial in the `r_i`
reducing to a single nonzero monomial."
* `normPoly W f`: the polynomial `s^{-ν f} f(s^W r)` with coefficients in the valuation ring;
* `aeval_scaled`: `f(s^W r) = s^{ν f} · (normPoly W f)(r)`;
* `map_residue_normPoly`: for independent `W` its reduction is the single monomial
  `c q^{α}` of the lowest term `c q^α` of `f`.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux

variable {b d : ℕ}

/-- The coefficients `c_α s^{α W - ν f}` are integral. -/
theorem normCoeff_mem (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) {α : Fin d →₀ ℕ}
    (hα : α ∈ f.support) :
    algebraMap ℂ (IterPuiseux b) (f.coeff α) *
      IterPuiseux.monomial b (expVal W α - polyVec W f) ∈ integers b :=
  Subring.mul_mem _ (algebraMap_mem_integers b _)
    (puiseuxMonomial_mem (lex_sub_nonneg (polyVec_le W hα)))

open Classical in
/-- The coefficient `c_α s^{α W - ν f}` of the normalized polynomial. -/
noncomputable def normCoeff (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ)
    (α : Fin d →₀ ℕ) : integers b :=
  if h : α ∈ f.support then ⟨_, normCoeff_mem W f h⟩ else 0

/-- The value of a normalized coefficient. -/
theorem coe_normCoeff (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) {α : Fin d →₀ ℕ}
    (hα : α ∈ f.support) :
    (normCoeff W f α : IterPuiseux b) = algebraMap ℂ (IterPuiseux b) (f.coeff α) *
      IterPuiseux.monomial b (expVal W α - polyVec W f) := by
  simp only [normCoeff, hα, ↓reduceDIte]

/-- **The normalized polynomial** `s^{-ν f} f(s^W r)`, with integral coefficients. -/
noncomputable def normPoly (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) (integers b) :=
  ∑ α ∈ f.support, MvPolynomial.monomial α (normCoeff W f α)

/-- `∏ (s^{W_i} r_i)^{α_i} = s^{α W} ∏ r_i^{α_i}`. -/
theorem prod_scaled_pow (W : Fin d → Fin b → ℚ) (r : Fin d → IterPuiseux b)
    (α : Fin d →₀ ℕ) :
    ∏ i, (IterPuiseux.monomial b (W i) * r i) ^ α i =
      IterPuiseux.monomial b (expVal W α) * ∏ i, r i ^ α i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← puiseuxMonomial_nsmul, expVal,
    puiseuxMonomial_sum, Nat.cast_smul_eq_nsmul]

/-- **`f(s^W r) = s^{ν f} · (normPoly W f)(r)`.** -/
theorem aeval_scaled (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ)
    (r : Fin d → integers b) :
    MvPolynomial.aeval (fun i => IterPuiseux.monomial b (W i) * (r i : IterPuiseux b)) f =
      IterPuiseux.monomial b (polyVec W f) *
        ((MvPolynomial.eval r (normPoly W f) : integers b) : IterPuiseux b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', normPoly, map_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  push_cast
  rw [coe_normCoeff W f hα, prod_scaled_pow]
  have h : IterPuiseux.monomial b (polyVec W f) *
      IterPuiseux.monomial b (expVal W α - polyVec W f) = IterPuiseux.monomial b (expVal W α) := by
    rw [← monomial_add, add_sub_cancel]
  calc algebraMap ℂ (IterPuiseux b) (f.coeff α) *
        (IterPuiseux.monomial b (expVal W α) * ∏ i, (r i : IterPuiseux b) ^ α i)
      = algebraMap ℂ (IterPuiseux b) (f.coeff α) * (IterPuiseux.monomial b (polyVec W f) *
          IterPuiseux.monomial b (expVal W α - polyVec W f)) *
          ∏ i, (r i : IterPuiseux b) ^ α i := by rw [h, mul_assoc]
    _ = _ := by ring

/-- **The reduction of a normalized polynomial is the lowest monomial** when `W` is
independent: `(normPoly W f) mod s = c_α q^α` with `α` the exponent of least value. -/
theorem map_residue_normPoly {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W)
    {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    (normPoly W f).map (residue b) =
      MvPolynomial.monomial (lowExp W f) (f.coeff (lowExp W f)) := by
  rw [normPoly, map_sum, Finset.sum_eq_single (lowExp W f)]
  · rw [MvPolynomial.map_monomial]
    congr 1
    have h : normCoeff W f (lowExp W f) =
        ⟨algebraMap ℂ (IterPuiseux b) (f.coeff (lowExp W f)), algebraMap_mem_integers b _⟩ := by
      apply Subtype.ext
      rw [coe_normCoeff W f (lowExp_mem W hf), expVal_lowExp W hf, sub_self, monomial_zero,
        mul_one]
    rw [h, residue_algebraMap]
  · intro α hα hne
    rw [MvPolynomial.map_monomial]
    have hpos := lex_sub_pos (polyVec_lt_expVal hW hα hne)
    have h : normCoeff W f α =
        ⟨algebraMap ℂ (IterPuiseux b) (f.coeff α), algebraMap_mem_integers b _⟩ *
          ⟨_, puiseuxMonomial_mem hpos.le⟩ := Subtype.ext (coe_normCoeff W f hα)
    rw [h, map_mul, residue_puiseuxMonomial_pos hpos, mul_zero, MvPolynomial.monomial_zero]
  · intro h
    exact absurd (lowExp_mem W hf) h

end Counting
