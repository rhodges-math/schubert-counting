module

public import SchubertCounting.Paper.CountingSpanGenericValuation
public import SchubertCounting.Paper.CountingPerturbEquivariantResidue

/-! # The residue of the rational generic target field -/

@[expose] public section

namespace Counting

open MvPolynomial
open scoped Polynomial

variable {n : ℕ}

/-- Complex constants in the rational target field. -/
noncomputable def genericTargetConstantMap (n : ℕ) : ℂ →+* GenericTargetField n :=
  (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n)).comp MvPolynomial.C

/-- The coefficient-field algebra used for residues of the rational target field. -/
@[instance_reducible]
noncomputable def genericTargetComplexAlgebra (n : ℕ) : Algebra ℂ (GenericTargetField n) :=
  (genericTargetConstantMap n).toAlgebra

attribute [local instance] genericTargetComplexAlgebra

/-- Independently weighted monomials have distinct values. -/
theorem genericMonomialWeight_injective_real {σ : Type*} [Fintype σ] {ω : σ → ℝ}
    (hω : LinearIndependent ℚ ω) : Function.Injective (genericMonomialWeight ω) := by
  have hv (m : σ →₀ ℕ) : genericMonomialWeight ω m = ∑ i, (m i : ℚ) • ω i := by
    change m.sum (fun i a => a • ω i) = _
    rw [Finsupp.sum_fintype m (fun i (k : ℕ) => k • ω i) (fun i => zero_nsmul (ω i))]
    simp only [Nat.cast_smul_eq_nsmul]
  intro x y h
  rw [hv, hv] at h
  have h0 : ∑ i, ((x i : ℚ) - y i) • ω i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hh := Fintype.linearIndependent_iff.mp hω _ h0
  ext i
  exact_mod_cast sub_eq_zero.mp (hh i)

/-- The value of a term with nonzero complex coefficient equals the monomial weight. -/
private theorem genericWeightedTerm_eq {ω : LowerPos n → ℝ}
    {p : MvPolynomial (LowerPos n) ℂ} {m : LowerPos n →₀ ℕ} (hm : m ∈ p.support) :
    weightedTerm (genericCoefficientValue ℝ) (genericMonomialWeight ω) p m =
      ↑(genericMonomialWeight ω m) := by
  rw [weightedTerm, genericCoefficientValue_ne_zero (mem_support_iff.mp hm), zero_add]

/-- The rational field valuation vanishes on every nonzero complex constant. -/
theorem genericTargetValuation_constant (ω : LowerPos n → ℝ) {c : ℂ} (hc : c ≠ 0) :
    genericTargetValuation ω (genericTargetConstantMap n c) = 0 := by
  classical
  change weightedGaussFrac (genericCoefficientValue ℝ) (genericMonomialWeight ω)
    (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n) (C c)) = 0
  rw [weightedGaussFrac_algebraMap, weightedGauss, support_C, ite_eq_right hc, Finset.inf_singleton,
    weightedTerm, coeff_C, ite_eq_left rfl, genericCoefficientValue_ne_zero hc, map_zero]
  simp

/-- The residue of an integral rational function is the quotient of the coefficients at its
common least exponent, or zero at positive value. -/
theorem genericTarget_exists_constant (ω : LowerPos n → ℝ) (hω : LinearIndependent ℚ ω)
    (x : GenericTargetField n) (hx : 0 ≤ genericTargetValuation ω x) :
    ∃ c : ℂ, 0 < genericTargetValuation ω (x - genericTargetConstantMap n c) := by
  classical
  by_cases hpos : 0 < genericTargetValuation ω x
  · exact ⟨0, by simpa using hpos⟩
  have hz : genericTargetValuation ω x = 0 := le_antisymm (le_of_not_gt hpos) hx
  obtain ⟨⟨P, Q⟩, rfl⟩ := IsLocalization.mk'_surjective
    (nonZeroDivisors (MvPolynomial (LowerPos n) ℂ)) x
  let v := genericCoefficientValue ℝ
  let w := genericMonomialWeight ω
  have hQn : (Q : MvPolynomial (LowerPos n) ℂ) ≠ 0 := nonZeroDivisors.ne_zero Q.property
  have hPn : P ≠ 0 := by
    intro h
    subst P
    change genericTargetValuation ω (IsLocalization.mk' (GenericTargetField n) 0 Q) = 0 at hz
    rw [IsLocalization.mk'_zero, AddValuation.map_zero] at hz
    exact WithTop.top_ne_coe hz
  obtain ⟨α, hα, hA⟩ := exists_weightedGauss_eq v w hPn
  obtain ⟨β, hβ, hB⟩ := exists_weightedGauss_eq v w hQn
  have hAv : weightedGauss v w P = ↑(w α) := hA.trans (genericWeightedTerm_eq hα)
  have hBv : weightedGauss v w (Q : MvPolynomial (LowerPos n) ℂ) = ↑(w β) :=
    hB.trans (genericWeightedTerm_eq hβ)
  have hEq : α = β := by
    apply genericMonomialWeight_injective_real hω
    change weightedGaussFrac v w (IsLocalization.mk' (GenericTargetField n) P Q) = 0 at hz
    rw [weightedGaussFrac_mk', hAv, hBv] at hz
    change (↑(w α - w β) : WithTop ℝ) = ↑(0 : ℝ) at hz
    exact sub_eq_zero.mp (WithTop.coe_inj.mp hz)
  subst β
  let c := P.coeff α / (Q : MvPolynomial (LowerPos n) ℂ).coeff α
  let R := P - C c * (Q : MvPolynomial (LowerPos n) ℂ)
  have hR : R.coeff α = 0 := by
    have hQα : (Q : MvPolynomial (LowerPos n) ℂ).coeff α ≠ 0 := mem_support_iff.mp hβ
    rw [show R.coeff α = (P - C c * (Q : MvPolynomial (LowerPos n) ℂ)).coeff α from rfl,
      AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C_mul]
    rw [div_mul_cancel₀ _ hQα, sub_self]
  have hsub : IsLocalization.mk' (GenericTargetField n) P Q - genericTargetConstantMap n c =
      IsLocalization.mk' (GenericTargetField n) R Q := by
    rw [IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div]
    have hQ' := (map_ne_zero_iff
      (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n))
      (IsFractionRing.injective _ _)).mpr hQn
    simp only [R, map_sub, map_mul]
    change _ - _ = _
    have hc' : genericTargetConstantMap n c =
        algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n) (C c) := rfl
    rw [hc']
    field_simp
  refine ⟨c, ?_⟩
  rw [hsub]
  change 0 < weightedGaussFrac v w (IsLocalization.mk' (GenericTargetField n) R Q)
  rw [weightedGaussFrac_mk', hBv]
  by_cases hRz : R = 0
  · simp [hRz]
  obtain ⟨i, hi, hRi⟩ := exists_weightedGauss_eq v w hRz
  have hi' : i ≠ α := fun e => (mem_support_iff.mp hi) (e.symm ▸ hR)
  have hne : w α ≠ w i := fun e => hi' ((genericMonomialWeight_injective_real hω e).symm)
  have hw : w α < w i := by
    apply lt_of_le_of_ne _ hne
    apply WithTop.coe_le_coe.mp
    by_cases hPi : P.coeff i = 0
    · have hQi : (Q : MvPolynomial (LowerPos n) ℂ).coeff i ≠ 0 := by
        intro h
        exact (mem_support_iff.mp hi) (by simp [R, coeff_C_mul, hPi, h])
      have hh := weightedGauss_le_term v w (Q : MvPolynomial (LowerPos n) ℂ) i
      rwa [hBv, genericWeightedTerm_eq (mem_support_iff.mpr hQi)] at hh
    · have hh := weightedGauss_le_term v w P i
      rwa [hAv, genericWeightedTerm_eq (mem_support_iff.mpr hPi)] at hh
  rw [hRi, genericWeightedTerm_eq hi]
  change (↑(0 : ℝ) : WithTop ℝ) < ↑(w i - w α)
  exact WithTop.coe_lt_coe.mpr (sub_pos.mpr hw)

/-- The residue field of the real-valued rational target field is the coefficient field. -/
theorem genericTarget_complexResidue (ω : LowerPos n → ℝ) (hω : LinearIndependent ℚ ω) :
    ComplexResidue (genericTargetValuation ω) :=
  ⟨fun _ => genericTargetValuation_constant ω, genericTarget_exists_constant ω hω⟩

end Counting
